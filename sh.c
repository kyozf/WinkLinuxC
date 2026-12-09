#define _GNU_SOURCE
#include <ctype.h>
#include <arpa/inet.h>
#include <ifaddrs.h>
#include <net/if.h>
#include <netinet/in.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <fnmatch.h>
#include <glob.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/types.h>
#include <sys/times.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#define VERSION "1.0b"
#define MAX_LINE 65536
#define MAX_TOKENS 8192
#define MAX_ARGS 4096
#define MAX_HISTORY 500
#define MAX_JOBS 128
#define HASH_ROUNDS 120000
#define PASSFILE_DEFAULT "/etc/winksh.passwd"

typedef struct {
    uint32_t h[8];
    uint64_t bits;
    unsigned char block[64];
    size_t used;
} SHA256_CTX;

static const uint32_t sha_k[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};

static uint32_t ror32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(SHA256_CTX *c, const unsigned char *p)
{
    uint32_t w[64],a,b,d,e,f,g,h,x,t1,t2,cc;
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)p[i*4] << 24) | ((uint32_t)p[i*4+1] << 16) | ((uint32_t)p[i*4+2] << 8) | p[i*4+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ror32(w[i-15],7) ^ ror32(w[i-15],18) ^ (w[i-15] >> 3);
        uint32_t s1 = ror32(w[i-2],17) ^ ror32(w[i-2],19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a=c->h[0]; b=c->h[1]; cc=c->h[2]; d=c->h[3]; e=c->h[4]; f=c->h[5]; g=c->h[6]; h=c->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t s1 = ror32(e,6) ^ ror32(e,11) ^ ror32(e,25);
        uint32_t ch = (e & f) ^ (~e & g);
        t1 = h + s1 + ch + sha_k[i] + w[i];
        uint32_t s0 = ror32(a,2) ^ ror32(a,13) ^ ror32(a,22);
        uint32_t maj = (a & b) ^ (a & cc) ^ (b & cc);
        t2 = s0 + maj;
        h=g; g=f; f=e; e=d+t1; d=cc; cc=b; b=a; a=t1+t2;
    }
    c->h[0]+=a; c->h[1]+=b; c->h[2]+=cc; c->h[3]+=d;
    c->h[4]+=e; c->h[5]+=f; c->h[6]+=g; c->h[7]+=h;
    x = 0;
    (void)x;
}

static void sha256_init(SHA256_CTX *c)
{
    static const uint32_t iv[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    memcpy(c->h, iv, sizeof(iv));
    c->bits = 0;
    c->used = 0;
}

static void sha256_update(SHA256_CTX *c, const void *data, size_t n)
{
    const unsigned char *p = data;
    c->bits += (uint64_t)n * 8;
    while (n) {
        size_t take = 64 - c->used;
        if (take > n) take = n;
        memcpy(c->block + c->used, p, take);
        c->used += take;
        p += take;
        n -= take;
        if (c->used == 64) {
            sha256_transform(c, c->block);
            c->used = 0;
        }
    }
}

static void sha256_final(SHA256_CTX *c, unsigned char out[32])
{
    uint64_t bits = c->bits;
    c->block[c->used++] = 0x80;
    if (c->used > 56) {
        while (c->used < 64) c->block[c->used++] = 0;
        sha256_transform(c, c->block);
        c->used = 0;
    }
    while (c->used < 56) c->block[c->used++] = 0;
    for (int i = 7; i >= 0; i--) c->block[c->used++] = (unsigned char)(bits >> (i * 8));
    sha256_transform(c, c->block);
    for (int i = 0; i < 8; i++) {
        out[i*4] = (unsigned char)(c->h[i] >> 24);
        out[i*4+1] = (unsigned char)(c->h[i] >> 16);
        out[i*4+2] = (unsigned char)(c->h[i] >> 8);
        out[i*4+3] = (unsigned char)c->h[i];
    }
    memset(c, 0, sizeof(*c));
}

static void hmac_sha256(const unsigned char *key, size_t keylen, const unsigned char *data, size_t len, unsigned char out[32])
{
    unsigned char k[64] = {0}, inner[32], ipad[64], opad[64];
    if (keylen > 64) {
        SHA256_CTX h;
        sha256_init(&h);
        sha256_update(&h, key, keylen);
        sha256_final(&h, k);
    } else memcpy(k, key, keylen);
    for (int i = 0; i < 64; i++) {
        ipad[i] = k[i] ^ 0x36;
        opad[i] = k[i] ^ 0x5c;
    }
    SHA256_CTX h;
    sha256_init(&h);
    sha256_update(&h, ipad, 64);
    sha256_update(&h, data, len);
    sha256_final(&h, inner);
    sha256_init(&h);
    sha256_update(&h, opad, 64);
    sha256_update(&h, inner, 32);
    sha256_final(&h, out);
    memset(k, 0, sizeof(k));
    memset(inner, 0, sizeof(inner));
    memset(ipad, 0, sizeof(ipad));
    memset(opad, 0, sizeof(opad));
}

static void pbkdf2_sha256(const char *password, const unsigned char *salt, size_t saltlen, unsigned rounds, unsigned char out[32])
{
    unsigned char block[64], u[32], t[32];
    memcpy(block, salt, saltlen);
    block[saltlen] = 0;
    block[saltlen+1] = 0;
    block[saltlen+2] = 0;
    block[saltlen+3] = 1;
    hmac_sha256((const unsigned char *)password, strlen(password), block, saltlen+4, u);
    memcpy(t, u, 32);
    for (unsigned i = 1; i < rounds; i++) {
        hmac_sha256((const unsigned char *)password, strlen(password), u, 32, u);
        for (int j = 0; j < 32; j++) t[j] ^= u[j];
    }
    memcpy(out, t, 32);
    memset(block, 0, sizeof(block));
    memset(u, 0, sizeof(u));
    memset(t, 0, sizeof(t));
}

static void hex_encode(const unsigned char *in, size_t n, char *out)
{
    static const char h[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        out[i*2] = h[in[i] >> 4];
        out[i*2+1] = h[in[i] & 15];
    }
    out[n*2] = 0;
}

static int hex_decode(const char *in, unsigned char *out, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        int a = isdigit((unsigned char)in[i*2]) ? in[i*2]-'0' : (tolower((unsigned char)in[i*2]) >= 'a' && tolower((unsigned char)in[i*2]) <= 'f' ? tolower((unsigned char)in[i*2])-'a'+10 : -1);
        int b = isdigit((unsigned char)in[i*2+1]) ? in[i*2+1]-'0' : (tolower((unsigned char)in[i*2+1]) >= 'a' && tolower((unsigned char)in[i*2+1]) <= 'f' ? tolower((unsigned char)in[i*2+1])-'a'+10 : -1);
        if (a < 0 || b < 0) return -1;
        out[i] = (unsigned char)((a << 4) | b);
    }
    return 0;
}

static char *trim_newline(char *s)
{
    size_t n = strlen(s);
    while (n && (s[n-1] == '\n' || s[n-1] == '\r')) s[--n] = 0;
    return s;
}

static int secure_random(unsigned char *out, size_t n)
{
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) return -1;
    size_t done = 0;
    while (done < n) {
        ssize_t r = read(fd, out + done, n - done);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) { close(fd); return -1; }
        done += (size_t)r;
    }
    close(fd);
    return 0;
}

static int read_secret(const char *prompt, char *out, size_t size)
{
    struct termios oldt, newt;
    int tty = isatty(STDIN_FILENO) && tcgetattr(STDIN_FILENO, &oldt) == 0;
    fputs(prompt, stdout);
    fflush(stdout);
    if (tty) {
        newt = oldt;
        newt.c_lflag &= (tcflag_t)~ECHO;
        if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &newt) < 0) tty = 0;
    }
    if (!fgets(out, (int)size, stdin)) {
        if (tty) tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
        return -1;
    }
    if (tty) {
        tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
        fputc('\n', stdout);
    }
    trim_newline(out);
    return 0;
}

static int valid_login(const char *s)
{
    if (!s[0] || strlen(s) > 32) return 0;
    for (size_t i = 0; s[i]; i++)
        if (!(isalnum((unsigned char)s[i]) || s[i] == '_' || s[i] == '-')) return 0;
    return 1;
}

static int save_password(const char *path, const char *password)
{
    unsigned char salt[16], hash[32];
    char salt_hex[33], hash_hex[65], tmp[PATH_MAX];
    if (secure_random(salt, sizeof(salt)) < 0) return -1;
    pbkdf2_sha256(password, salt, sizeof(salt), HASH_ROUNDS, hash);
    hex_encode(salt, sizeof(salt), salt_hex);
    hex_encode(hash, sizeof(hash), hash_hex);
    if (snprintf(tmp, sizeof(tmp), "%s.tmp.%ld", path, (long)getpid()) >= (int)sizeof(tmp)) return -1;
    int fd = open(tmp, O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (fd < 0) return -1;
    char line[256];
    int n = snprintf(line, sizeof(line), "WINKSH1:root:%s:%s:%u\n", salt_hex, hash_hex, HASH_ROUNDS);
    ssize_t wr = write(fd, line, (size_t)n);
    int saved = errno;
    if (fchmod(fd, 0600) < 0 || wr != n || fsync(fd) < 0) {
        saved = errno;
        close(fd);
        unlink(tmp);
        errno = saved;
        return -1;
    }
    close(fd);
    if (rename(tmp, path) < 0) {
        saved = errno;
        unlink(tmp);
        errno = saved;
        return -1;
    }
    memset(hash, 0, sizeof(hash));
    return 0;
}

static int verify_password(const char *path, const char *password)
{
    FILE *f = fopen(path, "r");
    if (!f) return errno == ENOENT ? 0 : -1;
    char line[512], format[32], username[40], salt_hex[40], hash_hex[80];
    unsigned rounds = 0;
    int ok = 0;
    if (fgets(line, sizeof(line), f) &&
        sscanf(line, "%31[^:]:%39[^:]:%39[^:]:%79[^:]:%u", format, username, salt_hex, hash_hex, &rounds) == 5 &&
        !strcmp(format, "WINKSH1") && !strcmp(username, "root") && rounds >= 10000 && rounds <= 1000000 &&
        strlen(salt_hex) == 32 && strlen(hash_hex) == 64) {
        unsigned char salt[16], expected[32], actual[32];
        if (hex_decode(salt_hex, salt, 16) == 0 && hex_decode(hash_hex, expected, 32) == 0) {
            pbkdf2_sha256(password, salt, sizeof(salt), rounds, actual);
            unsigned diff = 0;
            for (int i = 0; i < 32; i++) diff |= expected[i] ^ actual[i];
            ok = diff == 0;
            memset(expected, 0, sizeof(expected));
            memset(actual, 0, sizeof(actual));
        }
    }
    fclose(f);
    return ok;
}

static const char *password_path(void)
{
    const char *p = getenv("WINKSH_PASSWD_FILE");
    return p && *p ? p : PASSFILE_DEFAULT;
}

static int first_boot_setup(void)
{
    char login[64], password[1024], confirm[1024];
    puts("Welcome to WinkLinuxC.");
    puts("This system has not been initialized yet.");
    fputs("New login [root]: ", stdout);
    fflush(stdout);
    if (!fgets(login, sizeof(login), stdin)) return -1;
    trim_newline(login);
    if (!login[0]) strcpy(login, "root");
    if (strcmp(login, "root") != 0 || !valid_login(login)) {
        puts("The initial account must be root.");
        return -1;
    }
    if (read_secret("New password [root]: ", password, sizeof(password)) < 0) return -1;
    if (!password[0]) strcpy(password, "root");
    if (read_secret("Confirm password [root]: ", confirm, sizeof(confirm)) < 0) return -1;
    if (!confirm[0]) strcpy(confirm, "root");
    if (strcmp(password, confirm) != 0) {
        puts("Passwords do not match.");
        memset(password, 0, sizeof(password));
        memset(confirm, 0, sizeof(confirm));
        return -1;
    }
    if (save_password(password_path(), password) < 0) {
        fprintf(stderr, "winksh: cannot save account database: %s\n", strerror(errno));
        memset(password, 0, sizeof(password));
        memset(confirm, 0, sizeof(confirm));
        return -1;
    }
    memset(password, 0, sizeof(password));
    memset(confirm, 0, sizeof(confirm));
    puts("Account created. You are now logged in as root.");
    return 0;
}

static int authenticate(void)
{
    char login[64], password[1024];
    const char *path = password_path();
    if (access(path, F_OK) < 0 && errno == ENOENT) {
        if (first_boot_setup() < 0) return -1;
        setenv("USER", "root", 1);
        setenv("LOGNAME", "root", 1);
        setenv("HOME", "/root", 1);
        setenv("SHELL", "/bin/winksh", 1);
        chdir("/root");
        return 0;
    }
    for (;;) {
        fputs("WinkLinuxC login: ", stdout);
        fflush(stdout);
        if (!fgets(login, sizeof(login), stdin)) return -1;
        trim_newline(login);
        if (read_secret("Password: ", password, sizeof(password)) < 0) return -1;
        int result = strcmp(login, "root") == 0 ? verify_password(path, password) : 0;
        memset(password, 0, sizeof(password));
        if (result == 1) {
            setenv("USER", "root", 1);
            setenv("LOGNAME", "root", 1);
            setenv("HOME", "/root", 1);
            setenv("SHELL", "/bin/winksh", 1);
            chdir("/root");
            return 0;
        }
        if (result < 0) {
            fprintf(stderr, "winksh: cannot read account database: %s\n", strerror(errno));
            return -1;
        }
        puts("Login incorrect.");
        sleep(1);
    }
}

static volatile sig_atomic_t interrupted = 0;
static pid_t shell_pgid = -1;
static int shell_terminal = STDIN_FILENO;
static int interactive_shell = 0;
static int last_status = 0;
static int suppress_lex_errors = 0;
static int suppress_glob_expansion = 0;
static int parse_error = 0;
static pid_t last_background = 0;
static char *history[MAX_HISTORY];
static size_t history_count = 0;
static size_t history_pos = 0;
static char history_path[PATH_MAX];
static int should_exit = 0;
static int exit_status = 0;
static int loop_depth = 0;
static int loop_break = 0;
static int loop_continue = 0;
static char *script_name = NULL;
static char **positional = NULL;
static int positional_count = 0;

typedef struct {
    int id;
    pid_t pgid;
    char *command;
    int running;
} Job;

static Job jobs[MAX_JOBS];
static int job_count = 0;
static int next_job_id = 1;

static void on_signal(int sig)
{
    if (sig == SIGINT) interrupted = 1;
}

static char *xstrdup(const char *s)
{
    char *p = strdup(s ? s : "");
    if (!p) { perror("winksh"); exit(125); }
    return p;
}

static void *xrealloc(void *p, size_t n)
{
    void *q = realloc(p, n ? n : 1);
    if (!q) { perror("winksh"); exit(125); }
    return q;
}

static void history_add(const char *line)
{
    if (!line || !*line) return;
    if (history_count && !strcmp(history[history_count-1], line)) return;
    if (history_count == MAX_HISTORY) {
        free(history[0]);
        memmove(history, history+1, (MAX_HISTORY-1) * sizeof(history[0]));
        history_count--;
    }
    history[history_count++] = xstrdup(line);
    history_pos = history_count;
    if (history_path[0]) {
        FILE *f = fopen(history_path, "a");
        if (f) { fprintf(f, "%s\n", line); fclose(f); }
    }
}

static void history_load(void)
{
    const char *home = getenv("HOME");
    if (!home || !*home) return;
    snprintf(history_path, sizeof(history_path), "%s/.winksh_history", home);
    FILE *f = fopen(history_path, "r");
    if (!f) return;
    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, f) >= 0) {
        trim_newline(line);
        if (!*line) continue;
        if (history_count == MAX_HISTORY) {
            free(history[0]);
            memmove(history, history+1, (MAX_HISTORY-1) * sizeof(history[0]));
            history_count--;
        }
        history[history_count++] = xstrdup(line);
    }
    free(line);
    fclose(f);
    history_pos = history_count;
}

static void redraw_input_line(const char *prompt, const char *buffer, size_t len, size_t cursor)
{
    write(STDOUT_FILENO, "\r", 1);
    if (prompt) write(STDOUT_FILENO, prompt, strlen(prompt));
    if (len) write(STDOUT_FILENO, buffer, len);
    write(STDOUT_FILENO, "\033[K", 3);
    if (len > cursor) {
        char move[32];
        int n = snprintf(move, sizeof(move), "\033[%zuD", len - cursor);
        write(STDOUT_FILENO, move, (size_t)n);
    }
}

static void complete_input_word(const char *prompt, char *buffer, size_t size, size_t *len, size_t *cursor)
{
    size_t start = *cursor;
    while (start > 0 && !isspace((unsigned char)buffer[start-1])) start--;
    size_t plen = *cursor - start;
    if (!plen) { write(STDOUT_FILENO, "\a", 1); return; }
    char *prefix = strndup(buffer + start, plen);
    char *pattern = malloc(plen + 2);
    if (!prefix || !pattern) { free(prefix); free(pattern); return; }
    memcpy(pattern, prefix, plen);
    pattern[plen] = '*';
    pattern[plen+1] = 0;
    glob_t matches;
    memset(&matches, 0, sizeof(matches));
    int gr = glob(pattern, GLOB_MARK | GLOB_NOSORT, NULL, &matches);
    if (gr != 0 || matches.gl_pathc == 0) {
        write(STDOUT_FILENO, "\a", 1);
        globfree(&matches);
        free(prefix);
        free(pattern);
        return;
    }
    if (matches.gl_pathc == 1) {
        const char *match = matches.gl_pathv[0];
        size_t mlen = strlen(match);
        int directory = mlen && match[mlen-1] == '/';
        size_t extra = directory ? 0 : 1;
        if (start + mlen + extra + (*len - *cursor) + 1 < size) {
            memmove(buffer + start + mlen + extra, buffer + *cursor, *len - *cursor + 1);
            memcpy(buffer + start, match, mlen);
            if (extra) buffer[start + mlen] = ' ';
            *len = start + mlen + extra + (*len - *cursor);
            *cursor = start + mlen + extra;
            redraw_input_line(prompt, buffer, *len, *cursor);
        }
    } else {
        write(STDOUT_FILENO, "\n", 1);
        for (size_t i = 0; i < matches.gl_pathc; i++) printf("%s  ", matches.gl_pathv[i]);
        write(STDOUT_FILENO, "\n", 1);
        redraw_input_line(prompt, buffer, *len, *cursor);
    }
    globfree(&matches);
    free(prefix);
    free(pattern);
}

static int read_interactive_line(const char *prompt, char *buffer, size_t size)
{
    struct termios oldt, raw;
    if (!isatty(STDIN_FILENO) || tcgetattr(STDIN_FILENO, &oldt) < 0) {
        if (prompt) { fputs(prompt, stdout); fflush(stdout); }
        if (!fgets(buffer, (int)size, stdin)) return -1;
        trim_newline(buffer);
        return 1;
    }
    if (prompt) { fputs(prompt, stdout); fflush(stdout); }
    raw = oldt;
    raw.c_lflag &= (tcflag_t)~(ICANON | ECHO);
    raw.c_iflag &= (tcflag_t)~(IXON | ICRNL);
    raw.c_oflag |= OPOST;
    raw.c_cc[VMIN] = 1;
    raw.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw) < 0) return -1;
    size_t len = 0, cursor = 0;
    char draft[MAX_LINE] = "";
    int draft_saved = 0;
    buffer[0] = 0;
    history_pos = history_count;
    for (;;) {
        unsigned char c;
        ssize_t r = read(STDIN_FILENO, &c, 1);
        if (r < 0 && errno == EINTR) {
            if (interrupted) {
                interrupted = 0;
                write(STDOUT_FILENO, "^C\n", 3);
                tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
                buffer[0] = 0;
                return 0;
            }
            continue;
        }
        if (r <= 0) {
            tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
            return -1;
        }
        if (c == '\r' || c == '\n') {
            write(STDOUT_FILENO, "\n", 1);
            break;
        }
        if (c == 4) {
            if (!len) {
                tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
                return -1;
            }
            if (cursor < len) {
                memmove(buffer + cursor, buffer + cursor + 1, len - cursor);
                len--;
                buffer[len] = 0;
                redraw_input_line(prompt, buffer, len, cursor);
            }
            continue;
        }
        if (c == 3) {
            write(STDOUT_FILENO, "^C\n", 3);
            tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
            buffer[0] = 0;
            return 0;
        }
        if (c == 127 || c == 8) {
            if (cursor) {
                memmove(buffer + cursor - 1, buffer + cursor, len - cursor + 1);
                cursor--;
                len--;
                write(STDOUT_FILENO, "\b", 1);
                redraw_input_line(prompt, buffer, len, cursor);
            }
            continue;
        }
        if (c == 21) {
            len = cursor = 0;
            buffer[0] = 0;
            redraw_input_line(prompt, buffer, len, cursor);
            continue;
        }
        if (c == 23) {
            size_t old_cursor = cursor;
            while (cursor && isspace((unsigned char)buffer[cursor-1])) cursor--;
            while (cursor && !isspace((unsigned char)buffer[cursor-1])) cursor--;
            size_t removed = old_cursor - cursor;
            if (removed) {
                memmove(buffer + cursor, buffer + old_cursor, len - old_cursor + 1);
                len -= removed;
                redraw_input_line(prompt, buffer, len, cursor);
            }
            continue;
        }
        if (c == 1) {
            size_t move = cursor;
            cursor = 0;
            if (move) { char seq[32]; int n = snprintf(seq, sizeof(seq), "\033[%zuD", move); write(STDOUT_FILENO, seq, (size_t)n); }
            continue;
        }
        if (c == 5) {
            size_t move = len - cursor;
            cursor = len;
            if (move) { char seq[32]; int n = snprintf(seq, sizeof(seq), "\033[%zuC", move); write(STDOUT_FILENO, seq, (size_t)n); }
            continue;
        }
        if (c == 11) {
            len = cursor;
            buffer[len] = 0;
            write(STDOUT_FILENO, "\033[K", 3);
            continue;
        }
        if (c == '\t') {
            complete_input_word(prompt, buffer, size, &len, &cursor);
            continue;
        }
        if (c == 27) {
            unsigned char seq[3] = {0,0,0};
            if (read(STDIN_FILENO, &seq[0], 1) != 1 || seq[0] != '[') continue;
            if (read(STDIN_FILENO, &seq[1], 1) != 1) continue;
            if (seq[1] == 'A' || seq[1] == 'B') {
                if (seq[1] == 'A' && history_pos > 0) {
                    if (!draft_saved) { snprintf(draft, sizeof(draft), "%s", buffer); draft_saved = 1; }
                    history_pos--;
                    snprintf(buffer, size, "%s", history[history_pos]);
                } else if (seq[1] == 'B') {
                    if (history_pos < history_count) history_pos++;
                    if (history_pos == history_count) snprintf(buffer, size, "%s", draft);
                    else snprintf(buffer, size, "%s", history[history_pos]);
                }
                len = strlen(buffer);
                cursor = len;
                redraw_input_line(prompt, buffer, len, cursor);
            } else if (seq[1] == 'C' && cursor < len) {
                cursor++;
                write(STDOUT_FILENO, "\033[C", 3);
            } else if (seq[1] == 'D' && cursor > 0) {
                cursor--;
                write(STDOUT_FILENO, "\033[D", 3);
            } else if (seq[1] == 'H') {
                size_t move = cursor;
                cursor = 0;
                if (move) { char m[32]; int n = snprintf(m, sizeof(m), "\033[%zuD", move); write(STDOUT_FILENO, m, (size_t)n); }
            } else if (seq[1] == 'F') {
                size_t move = len - cursor;
                cursor = len;
                if (move) { char m[32]; int n = snprintf(m, sizeof(m), "\033[%zuC", move); write(STDOUT_FILENO, m, (size_t)n); }
            } else if (seq[1] == '3') {
                if (read(STDIN_FILENO, &seq[2], 1) == 1 && seq[2] == '~' && cursor < len) {
                    memmove(buffer + cursor, buffer + cursor + 1, len - cursor);
                    len--;
                    buffer[len] = 0;
                    redraw_input_line(prompt, buffer, len, cursor);
                }
            }
            continue;
        }
        if (c >= 32 && c != 127 && len + 1 < size) {
            memmove(buffer + cursor + 1, buffer + cursor, len - cursor + 1);
            buffer[cursor++] = (char)c;
            len++;
            write(STDOUT_FILENO, buffer + cursor - 1, len - cursor + 1);
            if (len > cursor) {
                char move[32];
                int n = snprintf(move, sizeof(move), "\033[%zuD", len - cursor);
                write(STDOUT_FILENO, move, (size_t)n);
            }
        }
    }
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
    buffer[len] = 0;
    return 1;
}

static char *make_prompt(void)
{
    const char *ps1 = getenv("PS1");
    if (!ps1 || !*ps1 || !strcmp(ps1, "\\u@winkc:\\w\\$ ")) {
        if (getenv("NO_COLOR")) ps1 = "☆〜（ゝ。∂） \\u@winkc:\\w \\$ ";
        else ps1 = "\033[1;38;5;141m☆〜（ゝ。∂）\033[0m \033[1;38;5;114m\\u\033[0m\033[97m@winkc\033[0m:\033[3;90m\\w\033[0m \033[1;97m\\$\033[0m ";
    }
    char host[128] = "winkc", cwd[PATH_MAX] = "/";
    gethostname(host, sizeof(host)-1);
    if (!getcwd(cwd, sizeof(cwd))) strcpy(cwd, "?");
    const char *user = getenv("USER");
    if (!user || !*user) user = "root";
    const char *home = getenv("HOME");
    char wd[PATH_MAX];
    if (home && *home && !strncmp(cwd, home, strlen(home)) && (cwd[strlen(home)] == '/' || cwd[strlen(home)] == 0)) {
        snprintf(wd, sizeof(wd), "~%s", cwd + strlen(home));
    } else snprintf(wd, sizeof(wd), "%s", cwd);
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    struct tm tmv;
    localtime_r(&ts.tv_sec, &tmv);
    char out[4096];
    size_t n = 0;
    for (size_t i = 0; ps1[i] && n + 32 < sizeof(out); i++) {
        if (ps1[i] == '\\' && ps1[i+1]) {
            char tmp[PATH_MAX] = "";
            switch (ps1[++i]) {
                case 'u': snprintf(tmp, sizeof(tmp), "%s", user); break;
                case 'h': snprintf(tmp, sizeof(tmp), "%s", host); break;
                case 'w': snprintf(tmp, sizeof(tmp), "%s", wd); break;
                case 'W': {
                    const char *p = strrchr(wd, '/');
                    snprintf(tmp, sizeof(tmp), "%s", p ? p+1 : wd);
                    break;
                }
                case '$': snprintf(tmp, sizeof(tmp), "%s", geteuid() == 0 ? "#" : "$"); break;
                case 't': strftime(tmp, sizeof(tmp), "%H:%M:%S", &tmv); break;
                case 'd': strftime(tmp, sizeof(tmp), "%a %b %d", &tmv); break;
                case 'n': snprintf(tmp, sizeof(tmp), "\n"); break;
                case 'e': snprintf(tmp, sizeof(tmp), "\033"); break;
                case '\\': snprintf(tmp, sizeof(tmp), "\\"); break;
                default: tmp[0] = '\\'; tmp[1] = ps1[i]; tmp[2] = 0; break;
            }
            size_t k = strlen(tmp);
            if (n + k < sizeof(out)) { memcpy(out+n, tmp, k); n += k; }
        } else out[n++] = ps1[i];
    }
    out[n] = 0;
    return xstrdup(out);
}

enum TokenType {
    TK_WORD, TK_SEMI, TK_AND, TK_OR, TK_PIPE, TK_AMP,
    TK_IN, TK_OUT, TK_APPEND, TK_ERR_OUT, TK_ERR_APPEND,
    TK_ERR_DUP, TK_BOTH_OUT, TK_BOTH_APPEND, TK_HERESTR,
    TK_LPAREN, TK_RPAREN, TK_DSEMI
};

typedef struct {
    enum TokenType type;
    char *text;
} Token;

typedef struct {
    Token *v;
    size_t n;
    size_t cap;
} TokenVec;

static void token_push(TokenVec *v, enum TokenType type, const char *text)
{
    if (v->n == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 32;
        v->v = xrealloc(v->v, v->cap * sizeof(v->v[0]));
    }
    v->v[v->n].type = type;
    v->v[v->n].text = text ? xstrdup(text) : NULL;
    v->n++;
    if (v->n > MAX_TOKENS) {
        fprintf(stderr, "winksh: too many tokens\n");
        exit(2);
    }
}

static int is_operator_start(char c)
{
    return c == ';' || c == '&' || c == '|' || c == '<' || c == '>' || c == '(' || c == ')';
}

static int lex_line(const char *line, TokenVec *out)
{
    size_t i = 0, n = strlen(line);
    while (i < n) {
        if (line[i] == '\n') { token_push(out, TK_SEMI, ";"); i++; continue; }
        if (line[i] == '\r') { i++; continue; }
        if (isspace((unsigned char)line[i])) { i++; continue; }
        if (line[i] == '#') {
            while (i < n && line[i] != '\n') i++;
            continue;
        }
        if (line[i] == '2' && i + 2 < n && line[i+1] == '>' && line[i+2] == '&' && i+3 < n && line[i+3] == '1') {
            token_push(out, TK_ERR_DUP, "2>&1"); i += 4; continue;
        }
        if (line[i] == '2' && i + 2 < n && line[i+1] == '>' && line[i+2] == '>') {
            token_push(out, TK_ERR_APPEND, "2>>"); i += 3; continue;
        }
        if (line[i] == '2' && i + 1 < n && line[i+1] == '>') {
            token_push(out, TK_ERR_OUT, "2>"); i += 2; continue;
        }
        if (line[i] == '&' && i + 2 < n && line[i+1] == '>' && line[i+2] == '>') {
            token_push(out, TK_BOTH_APPEND, "&>>"); i += 3; continue;
        }
        if (line[i] == '&' && i + 1 < n && line[i+1] == '>') {
            token_push(out, TK_BOTH_OUT, "&>"); i += 2; continue;
        }
        if (line[i] == '<' && i + 2 < n && line[i+1] == '<' && line[i+2] == '<') {
            token_push(out, TK_HERESTR, "<<<"); i += 3; continue;
        }
        if (line[i] == '>' && i + 1 < n && line[i+1] == '>') {
            token_push(out, TK_APPEND, ">>"); i += 2; continue;
        }
        if (line[i] == '&' && i + 1 < n && line[i+1] == '&') {
            token_push(out, TK_AND, "&&"); i += 2; continue;
        }
        if (line[i] == '|' && i + 1 < n && line[i+1] == '|') {
            token_push(out, TK_OR, "||"); i += 2; continue;
        }
        if (line[i] == ';' && i + 1 < n && line[i+1] == ';') { token_push(out, TK_DSEMI, ";;"); i += 2; continue; }
        if (line[i] == ';') { token_push(out, TK_SEMI, ";"); i++; continue; }
        if (line[i] == '&') { token_push(out, TK_AMP, "&"); i++; continue; }
        if (line[i] == '|') { token_push(out, TK_PIPE, "|"); i++; continue; }
        if (line[i] == '<') { token_push(out, TK_IN, "<"); i++; continue; }
        if (line[i] == '>') { token_push(out, TK_OUT, ">"); i++; continue; }
        if (line[i] == '(') { token_push(out, TK_LPAREN, "("); i++; continue; }
        if (line[i] == ')') { token_push(out, TK_RPAREN, ")"); i++; continue; }
        size_t cap = 64, len = 0;
        char *word = malloc(cap);
        if (!word) return -1;
        int quote = 0, subdepth = 0, backtick = 0;
        while (i < n) {
            char c = line[i];
            if (!quote && !subdepth && !backtick && (isspace((unsigned char)c) || is_operator_start(c))) break;
            if (c == '\\' && quote != '\'') {
                if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = line[i++];
                if (i < n) word[len++] = line[i++];
                continue;
            }
            if (c == '\'' && quote != '"' && !backtick) {
                if (!quote) quote = '\'';
                else if (quote == '\'') quote = 0;
                if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = line[i++];
                continue;
            }
            if (c == '"' && quote != '\'' && !backtick) {
                if (!quote) quote = '"';
                else if (quote == '"') quote = 0;
                if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = line[i++];
                continue;
            }
            if (!quote && c == '`') backtick = !backtick;
            if (!quote && !backtick && c == '$' && i + 1 < n && line[i+1] == '(') {
                subdepth++;
                if (len + 3 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = line[i++];
                word[len++] = line[i++];
                continue;
            }
            if (subdepth && c == '(') subdepth++;
            else if (subdepth && c == ')') subdepth--;
            if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
            word[len++] = line[i++];
        }
        if (quote || subdepth || backtick) {
            free(word);
            if (!suppress_lex_errors) fprintf(stderr, "winksh: unmatched quote or command substitution\n");
            return -1;
        }
        word[len] = 0;
        if (!len) { free(word); i++; continue; }
        token_push(out, TK_WORD, word);
        free(word);
    }
    return 0;
}

enum RedirType { RD_IN, RD_OUT, RD_APPEND, RD_ERR_OUT, RD_ERR_APPEND, RD_ERR_DUP, RD_BOTH_OUT, RD_BOTH_APPEND, RD_HERESTR };

typedef struct Redir {
    enum RedirType type;
    char *target;
    struct Redir *next;
} Redir;

enum AstType { AST_SIMPLE, AST_SUBSHELL, AST_PIPE, AST_AND, AST_OR, AST_LIST, AST_BG, AST_IF, AST_WHILE, AST_UNTIL, AST_FOR, AST_CASE };

typedef struct Ast Ast;

typedef struct CaseArm {
    char **patterns;
    size_t pattern_count;
    Ast *body;
} CaseArm;

struct Ast {
    enum AstType type;
    struct Ast *left;
    struct Ast *right;
    struct Ast *third;
    char *name;
    char **words;
    size_t word_count;
    struct CaseArm *case_arms;
    size_t case_arm_count;
    Redir *redirs;
    Redir *redirs_tail;
};

typedef struct {
    Token *tokens;
    size_t count;
    size_t pos;
    int error;
} Parser;

static Ast *ast_new(enum AstType type)
{
    Ast *a = calloc(1, sizeof(*a));
    if (!a) { perror("winksh"); exit(125); }
    a->type = type;
    return a;
}

static void ast_free(Ast *a)
{
    if (!a) return;
    ast_free(a->left);
    ast_free(a->right);
    ast_free(a->third);
    free(a->name);
    for (size_t i = 0; i < a->word_count; i++) free(a->words[i]);
    free(a->words);
    for (size_t i = 0; i < a->case_arm_count; i++) {
        for (size_t j = 0; j < a->case_arms[i].pattern_count; j++) free(a->case_arms[i].patterns[j]);
        free(a->case_arms[i].patterns);
        ast_free(a->case_arms[i].body);
    }
    free(a->case_arms);
    Redir *r = a->redirs;
    while (r) {
        Redir *next = r->next;
        free(r->target);
        free(r);
        r = next;
    }
    free(a);
}

static void ast_add_word(Ast *a, const char *word)
{
    if (a->word_count >= MAX_ARGS) { fprintf(stderr, "winksh: too many arguments\n"); exit(2); }
    a->words = xrealloc(a->words, (a->word_count + 1) * sizeof(a->words[0]));
    a->words[a->word_count++] = xstrdup(word);
}

static void ast_add_redir(Ast *a, enum RedirType type, const char *target)
{
    Redir *r = calloc(1, sizeof(*r));
    if (!r) { perror("winksh"); exit(125); }
    r->type = type;
    r->target = target ? xstrdup(target) : NULL;
    if (a->redirs_tail) a->redirs_tail->next = r;
    else a->redirs = r;
    a->redirs_tail = r;
}

static int is_control(enum TokenType t)
{
    return t == TK_SEMI || t == TK_DSEMI || t == TK_AND || t == TK_OR || t == TK_PIPE || t == TK_AMP || t == TK_RPAREN;
}

static int is_redirection(enum TokenType t)
{
    return t == TK_IN || t == TK_OUT || t == TK_APPEND || t == TK_ERR_OUT || t == TK_ERR_APPEND ||
           t == TK_ERR_DUP || t == TK_BOTH_OUT || t == TK_BOTH_APPEND || t == TK_HERESTR;
}

static int valid_identifier(const char *s);
static Ast *parse_list(Parser *p, int stop_rparen);
static Ast *parse_andor(Parser *p);
static Ast *parse_pipeline(Parser *p);
static Ast *parse_command(Parser *p);

static int parser_word_is(Parser *p, const char *word)
{
    return p->pos < p->count && p->tokens[p->pos].type == TK_WORD && !strcmp(p->tokens[p->pos].text, word);
}

static int parser_block_stop(Parser *p)
{
    return parser_word_is(p, "then") || parser_word_is(p, "else") || parser_word_is(p, "fi") ||
           parser_word_is(p, "do") || parser_word_is(p, "done") || parser_word_is(p, "esac");
}

static int parser_expect_word(Parser *p, const char *word)
{
    if (!parser_word_is(p, word)) { p->error = 1; return 0; }
    p->pos++;
    return 1;
}

static Ast *parse_if(Parser *p)
{
    p->pos++;
    Ast *a = ast_new(AST_IF);
    a->left = parse_list(p, 0);
    if (!a->left || !parser_expect_word(p, "then")) { ast_free(a); return NULL; }
    a->right = parse_list(p, 0);
    if (!a->right) { p->error = 1; ast_free(a); return NULL; }
    if (parser_word_is(p, "else")) {
        p->pos++;
        a->third = parse_list(p, 0);
        if (!a->third) { p->error = 1; ast_free(a); return NULL; }
    }
    if (!parser_expect_word(p, "fi")) { ast_free(a); return NULL; }
    return a;
}

static Ast *parse_while(Parser *p, int until)
{
    p->pos++;
    Ast *a = ast_new(until ? AST_UNTIL : AST_WHILE);
    a->left = parse_list(p, 0);
    if (!a->left || !parser_expect_word(p, "do")) { ast_free(a); return NULL; }
    a->right = parse_list(p, 0);
    if (!a->right || !parser_expect_word(p, "done")) { ast_free(a); return NULL; }
    return a;
}

static Ast *parse_for(Parser *p)
{
    p->pos++;
    if (p->pos >= p->count || p->tokens[p->pos].type != TK_WORD || !valid_identifier(p->tokens[p->pos].text)) {
        p->error = 1;
        return NULL;
    }
    Ast *a = ast_new(AST_FOR);
    a->name = xstrdup(p->tokens[p->pos++].text);
    if (parser_word_is(p, "in")) {
        p->pos++;
        while (p->pos < p->count && p->tokens[p->pos].type == TK_WORD) ast_add_word(a, p->tokens[p->pos++].text);
    }
    if (p->pos < p->count && p->tokens[p->pos].type == TK_SEMI) p->pos++;
    if (!parser_expect_word(p, "do")) { ast_free(a); return NULL; }
    a->right = parse_list(p, 0);
    if (!a->right || !parser_expect_word(p, "done")) { ast_free(a); return NULL; }
    return a;
}

static void case_arm_add_pattern(CaseArm *arm, const char *pattern)
{
    arm->patterns = xrealloc(arm->patterns, (arm->pattern_count + 1) * sizeof(char *));
    arm->patterns[arm->pattern_count++] = xstrdup(pattern);
}

static Ast *parse_case(Parser *p)
{
    p->pos++;
    if (p->pos >= p->count || p->tokens[p->pos].type != TK_WORD) { p->error = 1; return NULL; }
    Ast *a = ast_new(AST_CASE);
    ast_add_word(a, p->tokens[p->pos++].text);
    if (!parser_expect_word(p, "in")) { ast_free(a); return NULL; }
    if (p->pos < p->count && p->tokens[p->pos].type == TK_SEMI) p->pos++;
    while (p->pos < p->count && !parser_word_is(p, "esac")) {
        if (p->tokens[p->pos].type == TK_SEMI) { p->pos++; continue; }
        CaseArm arm = {0};
        while (p->pos < p->count && p->tokens[p->pos].type != TK_RPAREN) {
            if (p->tokens[p->pos].type == TK_WORD) case_arm_add_pattern(&arm, p->tokens[p->pos++].text);
            else if (p->tokens[p->pos].type == TK_PIPE) p->pos++;
            else { p->error = 1; break; }
        }
        if (p->error || !arm.pattern_count || p->pos >= p->count || p->tokens[p->pos].type != TK_RPAREN) {
            for (size_t j = 0; j < arm.pattern_count; j++) free(arm.patterns[j]);
            free(arm.patterns);
            p->error = 1;
            ast_free(a);
            return NULL;
        }
        p->pos++;
        arm.body = parse_list(p, 0);
        if (!arm.body) {
            for (size_t j = 0; j < arm.pattern_count; j++) free(arm.patterns[j]);
            free(arm.patterns);
            p->error = 1;
            ast_free(a);
            return NULL;
        }
        a->case_arms = xrealloc(a->case_arms, (a->case_arm_count + 1) * sizeof(CaseArm));
        a->case_arms[a->case_arm_count++] = arm;
        if (p->pos < p->count && p->tokens[p->pos].type == TK_DSEMI) p->pos++;
        else if (!parser_word_is(p, "esac")) { p->error = 1; ast_free(a); return NULL; }
    }
    if (!parser_expect_word(p, "esac")) { ast_free(a); return NULL; }
    return a;
}

static Ast *parse_command(Parser *p)
{
    if (parser_word_is(p, "if")) return parse_if(p);
    if (parser_word_is(p, "while")) return parse_while(p, 0);
    if (parser_word_is(p, "until")) return parse_while(p, 1);
    if (parser_word_is(p, "for")) return parse_for(p);
    if (parser_word_is(p, "case")) return parse_case(p);
    Ast *a;
    if (p->pos < p->count && p->tokens[p->pos].type == TK_LPAREN) {
        p->pos++;
        a = ast_new(AST_SUBSHELL);
        a->left = parse_list(p, 1);
        if (p->pos >= p->count || p->tokens[p->pos].type != TK_RPAREN) {
            p->error = 1;
            ast_free(a);
            return NULL;
        }
        p->pos++;
    } else a = ast_new(AST_SIMPLE);
    while (p->pos < p->count && !is_control(p->tokens[p->pos].type)) {
        Token *t = &p->tokens[p->pos++];
        if (t->type == TK_WORD) {
            if (a->type != AST_SIMPLE) {
                p->error = 1;
                ast_free(a);
                return NULL;
            }
            ast_add_word(a, t->text);
            continue;
        }
        if (is_redirection(t->type)) {
            enum RedirType rt;
            if (t->type == TK_ERR_DUP) { ast_add_redir(a, RD_ERR_DUP, NULL); continue; }
            if (p->pos >= p->count || p->tokens[p->pos].type != TK_WORD) {
                p->error = 1;
                ast_free(a);
                return NULL;
            }
            const char *target = p->tokens[p->pos++].text;
            switch (t->type) {
                case TK_IN: rt = RD_IN; break;
                case TK_OUT: rt = RD_OUT; break;
                case TK_APPEND: rt = RD_APPEND; break;
                case TK_ERR_OUT: rt = RD_ERR_OUT; break;
                case TK_ERR_APPEND: rt = RD_ERR_APPEND; break;
                case TK_BOTH_OUT: rt = RD_BOTH_OUT; break;
                case TK_BOTH_APPEND: rt = RD_BOTH_APPEND; break;
                case TK_HERESTR: rt = RD_HERESTR; break;
                default: p->error = 1; ast_free(a); return NULL;
            }
            ast_add_redir(a, rt, target);
            continue;
        }
        p->error = 1;
        ast_free(a);
        return NULL;
    }
    if (a->type == AST_SIMPLE && a->word_count == 0 && a->redirs == NULL) {
        p->error = 1;
        ast_free(a);
        return NULL;
    }
    return a;
}

static Ast *parse_pipeline(Parser *p)
{
    Ast *left = parse_command(p);
    if (!left) return NULL;
    while (p->pos < p->count && p->tokens[p->pos].type == TK_PIPE) {
        p->pos++;
        Ast *right = parse_command(p);
        if (!right) { ast_free(left); p->error = 1; return NULL; }
        Ast *node = ast_new(AST_PIPE);
        node->left = left;
        node->right = right;
        left = node;
    }
    return left;
}

static Ast *parse_andor(Parser *p)
{
    Ast *left = parse_pipeline(p);
    if (!left) return NULL;
    while (p->pos < p->count && (p->tokens[p->pos].type == TK_AND || p->tokens[p->pos].type == TK_OR)) {
        enum TokenType op = p->tokens[p->pos++].type;
        Ast *right = parse_pipeline(p);
        if (!right) { ast_free(left); p->error = 1; return NULL; }
        Ast *node = ast_new(op == TK_AND ? AST_AND : AST_OR);
        node->left = left;
        node->right = right;
        left = node;
    }
    return left;
}

static Ast *parse_list(Parser *p, int stop_rparen)
{
    Ast *left = NULL;
    while (p->pos < p->count) {
        if (parser_block_stop(p) || p->tokens[p->pos].type == TK_DSEMI) break;
        if (p->tokens[p->pos].type == TK_RPAREN) {
            if (stop_rparen) break;
            p->error = 1;
            ast_free(left);
            return NULL;
        }
        if (p->tokens[p->pos].type == TK_SEMI) { p->pos++; continue; }
        if (p->tokens[p->pos].type == TK_AMP) { p->pos++; continue; }
        Ast *part = parse_andor(p);
        if (!part) {
            if (!left) return NULL;
            ast_free(left);
            p->error = 1;
            return NULL;
        }
        int background = 0;
        int had_separator = 0;
        if (p->pos < p->count && p->tokens[p->pos].type == TK_AMP) {
            p->pos++;
            background = 1;
            had_separator = 1;
        }
        if (background) {
            Ast *bg = ast_new(AST_BG);
            bg->left = part;
            part = bg;
        }
        if (!left) left = part;
        else {
            Ast *seq = ast_new(AST_LIST);
            seq->left = left;
            seq->right = part;
            left = seq;
        }
        if (p->pos < p->count && p->tokens[p->pos].type == TK_SEMI) p->pos++;
        else if (!had_separator && p->pos < p->count && p->tokens[p->pos].type != TK_RPAREN && p->tokens[p->pos].type != TK_DSEMI && !stop_rparen) {
            p->error = 1;
            ast_free(left);
            return NULL;
        }
    }
    return left;
}

static void tokenvec_free(TokenVec *v)
{
    for (size_t i = 0; i < v->n; i++) free(v->v[i].text);
    free(v->v);
    memset(v, 0, sizeof(*v));
}

static Ast *parse_text(const char *line)
{
    TokenVec tv = {0};
    if (lex_line(line, &tv) < 0) { parse_error = 1; tokenvec_free(&tv); return NULL; }
    if (!tv.n) { tokenvec_free(&tv); return NULL; }
    Parser p = {.tokens = tv.v, .count = tv.n, .pos = 0, .error = 0};
    Ast *root = parse_list(&p, 0);
    if (p.error || p.pos != p.count) {
        fprintf(stderr, "winksh: syntax error\n");
        parse_error = 1;
        ast_free(root);
        root = NULL;
    }
    tokenvec_free(&tv);
    return root;
}

typedef struct {
    char *value;
    char *pattern;
    size_t len;
    size_t plen;
    size_t cap;
    int started;
    int glob_active;
} FieldBuilder;

typedef struct {
    char **v;
    size_t n;
    size_t cap;
} StringVec;

static void vec_push(StringVec *v, const char *s)
{
    if (v->n == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->v = xrealloc(v->v, v->cap * sizeof(v->v[0]));
    }
    v->v[v->n++] = xstrdup(s);
}

static void vec_free(StringVec *v)
{
    for (size_t i = 0; i < v->n; i++) free(v->v[i]);
    free(v->v);
    memset(v, 0, sizeof(*v));
}

static void builder_init(FieldBuilder *b)
{
    memset(b, 0, sizeof(*b));
    b->cap = 64;
    b->value = calloc(1, b->cap);
    b->pattern = calloc(1, b->cap * 2);
    if (!b->value || !b->pattern) { perror("winksh"); exit(125); }
}

static void builder_reserve(FieldBuilder *b, size_t extra)
{
    if (b->len + extra + 2 <= b->cap && b->plen + extra + 2 <= b->cap * 2) return;
    while (b->len + extra + 2 > b->cap || b->plen + extra + 2 > b->cap * 2) b->cap *= 2;
    b->value = xrealloc(b->value, b->cap);
    b->pattern = xrealloc(b->pattern, b->cap * 2);
}

static void builder_append(FieldBuilder *b, char c, int quoted)
{
    builder_reserve(b, quoted ? 2 : 1);
    b->value[b->len++] = c;
    b->value[b->len] = 0;
    if (quoted && (c == '*' || c == '?' || c == '[' || c == '\\')) b->pattern[b->plen++] = '\\';
    b->pattern[b->plen++] = c;
    b->pattern[b->plen] = 0;
    if (!suppress_glob_expansion && !quoted && (c == '*' || c == '?' || c == '[')) b->glob_active = 1;
    b->started = 1;
}

static void builder_finish(FieldBuilder *b, StringVec *out)
{
    if (!b->started) return;
    if (b->glob_active) {
        glob_t g;
        memset(&g, 0, sizeof(g));
        int r = glob(b->pattern, 0, NULL, &g);
        if (r == 0 && g.gl_pathc) {
            for (size_t i = 0; i < g.gl_pathc; i++) vec_push(out, g.gl_pathv[i]);
        } else vec_push(out, b->value);
        globfree(&g);
    } else vec_push(out, b->value);
    b->len = 0;
    b->plen = 0;
    b->value[0] = 0;
    b->pattern[0] = 0;
    b->started = 0;
    b->glob_active = 0;
}

static void builder_free(FieldBuilder *b)
{
    free(b->value);
    free(b->pattern);
    memset(b, 0, sizeof(*b));
}

static char *capture_command(const char *command);
static int execute_text(const char *line);
static int run_script(const char *path);

static char *parameter_value(const char *name)
{
    char tmp[128];
    if (!strcmp(name, "?")) { snprintf(tmp, sizeof(tmp), "%d", last_status); return xstrdup(tmp); }
    if (!strcmp(name, "$$")) { snprintf(tmp, sizeof(tmp), "%ld", (long)getpid()); return xstrdup(tmp); }
    if (!strcmp(name, "!")) { snprintf(tmp, sizeof(tmp), "%ld", (long)last_background); return xstrdup(tmp); }
    if (!strcmp(name, "#")) { snprintf(tmp, sizeof(tmp), "%d", positional_count); return xstrdup(tmp); }
    if (!strcmp(name, "0")) return xstrdup(script_name ? script_name : "winksh");
    if (!strcmp(name, "@") || !strcmp(name, "*")) {
        size_t n = 1;
        for (int i = 0; i < positional_count; i++) n += strlen(positional[i]) + 1;
        char *s = calloc(1, n);
        if (!s) { perror("winksh"); exit(125); }
        for (int i = 0; i < positional_count; i++) {
            if (i) strcat(s, " ");
            strcat(s, positional[i]);
        }
        return s;
    }
    if (name[0] && !name[1] && isdigit((unsigned char)name[0])) {
        int k = name[0] - '0';
        if (k > 0 && k <= positional_count) return xstrdup(positional[k-1]);
        return xstrdup("");
    }
    const char *v = getenv(name);
    return xstrdup(v ? v : "");
}

static int is_var_start(char c)
{
    return isalpha((unsigned char)c) || c == '_';
}

static size_t parse_parameter(const char *s, size_t i, char **value)
{
    size_t p = i + 1;
    if (s[p] == '{') {
        size_t start = ++p;
        while (s[p] && s[p] != '}') p++;
        if (!s[p]) { *value = xstrdup("$"); return i + 1; }
        char *expr = strndup(s + start, p - start);
        char *op = NULL;
        size_t exprlen = strlen(expr);
        for (size_t k = exprlen; k > 0; k--) {
            char *q = expr + k - 1;
            if (*q == ':' && (q[1] == '-' || q[1] == '+' || q[1] == '=' || q[1] == '?')) { op = q; break; }
        }
        if (op) {
            char action = op[1];
            *op = 0;
            char *current = parameter_value(expr);
            char *fallback = op + 2;
            if (action == '-' && !*current) { free(current); current = xstrdup(fallback); }
            else if (action == '+' && *current) { free(current); current = xstrdup(fallback); }
            else if (action == '=' && !*current) { setenv(expr, fallback, 1); free(current); current = xstrdup(fallback); }
            else if (action == '?' && !*current) {
                fprintf(stderr, "winksh: %s\n", *fallback ? fallback : "parameter is unset or empty");
                free(current);
                current = xstrdup("");
                last_status = 1;
            }
            *value = current;
        } else *value = parameter_value(expr);
        size_t next = p + 1;
        free(expr);
        return next;
    }
    if (s[p] == '?' || s[p] == '!' || s[p] == '#' || s[p] == '$' || s[p] == '@' || s[p] == '*') {
        char name[3] = {s[p], 0, 0};
        if (name[0] == '$') strcpy(name, "$$");
        *value = parameter_value(name);
        return p + 1;
    }
    if (isdigit((unsigned char)s[p])) {
        char name[2] = {s[p], 0};
        *value = parameter_value(name);
        return p + 1;
    }
    if (is_var_start(s[p])) {
        size_t start = p++;
        while (isalnum((unsigned char)s[p]) || s[p] == '_') p++;
        char *name = strndup(s + start, p - start);
        *value = parameter_value(name);
        free(name);
        return p;
    }
    *value = xstrdup("$");
    return i + 1;
}

static size_t find_command_end(const char *s, size_t start)
{
    int depth = 1, quote = 0;
    for (size_t i = start; s[i]; i++) {
        if (s[i] == '\\' && quote != '\'') { if (s[i+1]) i++; continue; }
        if (s[i] == '\'' && quote != '"') { quote = quote == '\'' ? 0 : '\''; continue; }
        if (s[i] == '"' && quote != '\'') { quote = quote == '"' ? 0 : '"'; continue; }
        if (quote) continue;
        if (s[i] == '(') depth++;
        if (s[i] == ')') {
            depth--;
            if (depth == 0) return i;
        }
    }
    return strlen(s);
}

static void append_expansion(FieldBuilder *b, StringVec *fields, const char *text, int quoted)
{
    for (size_t i = 0; text[i]; i++) {
        unsigned char c = (unsigned char)text[i];
        if (!quoted && isspace(c)) {
            builder_finish(b, fields);
            continue;
        }
        builder_append(b, (char)c, quoted);
    }
}

typedef struct {
    const char *s;
    int error;
} ArithParser;

static void arith_space(ArithParser *p)
{
    while (isspace((unsigned char)*p->s)) p->s++;
}

static long long arith_expr(ArithParser *p);

static long long arith_primary(ArithParser *p)
{
    arith_space(p);
    if (*p->s == '(') {
        p->s++;
        long long v = arith_expr(p);
        arith_space(p);
        if (*p->s != ')') p->error = 1;
        else p->s++;
        return v;
    }
    if (*p->s == '+' || *p->s == '-' || *p->s == '!' || *p->s == '~') {
        char op = *p->s++;
        long long v = arith_primary(p);
        if (op == '-') return -v;
        if (op == '!') return !v;
        if (op == '~') return ~v;
        return v;
    }
    if (isdigit((unsigned char)*p->s)) {
        char *end;
        long long v = strtoll(p->s, &end, 0);
        if (end == p->s) p->error = 1;
        else p->s = end;
        return v;
    }
    if (is_var_start(*p->s)) {
        char name[256];
        size_t n = 0;
        while ((isalnum((unsigned char)*p->s) || *p->s == '_') && n + 1 < sizeof(name)) name[n++] = *p->s++;
        name[n] = 0;
        const char *value = getenv(name);
        return value ? strtoll(value, NULL, 0) : 0;
    }
    p->error = 1;
    return 0;
}

static long long arith_mul(ArithParser *p)
{
    long long v = arith_primary(p);
    for (;;) {
        arith_space(p);
        char op = *p->s;
        if (op != '*' && op != '/' && op != '%') return v;
        p->s++;
        long long r = arith_primary(p);
        if ((op == '/' || op == '%') && r == 0) { p->error = 1; return 0; }
        if (op == '*') v *= r;
        else if (op == '/') v /= r;
        else v %= r;
    }
}

static long long arith_expr(ArithParser *p)
{
    long long v = arith_mul(p);
    for (;;) {
        arith_space(p);
        char op = *p->s;
        if (op != '+' && op != '-') return v;
        p->s++;
        long long r = arith_mul(p);
        if (op == '+') v += r;
        else v -= r;
    }
}

static long long arithmetic_value(const char *s, int *ok)
{
    ArithParser p = {.s = s, .error = 0};
    long long value = arith_expr(&p);
    arith_space(&p);
    if (*p.s) p.error = 1;
    *ok = !p.error;
    return value;
}

static size_t find_arithmetic_end(const char *s, size_t start)
{
    int depth = 2, quote = 0;
    for (size_t i = start; s[i]; i++) {
        if (s[i] == '\\' && quote != '\'') { if (s[i+1]) i++; continue; }
        if (s[i] == '\'' && quote != '"') { quote = quote == '\'' ? 0 : '\''; continue; }
        if (s[i] == '"' && quote != '\'') { quote = quote == '"' ? 0 : '"'; continue; }
        if (quote) continue;
        if (s[i] == '(') depth++;
        else if (s[i] == ')') {
            depth--;
            if (depth == 0) return i;
        }
    }
    return strlen(s);
}

static int expand_word(const char *raw, StringVec *fields)
{
    FieldBuilder b;
    builder_init(&b);
    int quote = 0;
    for (size_t i = 0; raw[i];) {
        char c = raw[i];
        if (c == '\'' && quote != '"') {
            quote = quote == '\'' ? 0 : '\'';
            b.started = 1;
            i++;
            continue;
        }
        if (c == '"' && quote != '\'') {
            quote = quote == '"' ? 0 : '"';
            b.started = 1;
            i++;
            continue;
        }
        if (c == '\\' && quote != '\'') {
            if (raw[i+1]) {
                char next = raw[i+1];
                if (quote == '"' && next != '$' && next != '`' && next != '"' && next != '\\' && next != '\n') {
                    builder_append(&b, '\\', 1);
                    builder_append(&b, next, 1);
                } else builder_append(&b, next, 1);
                i += 2;
            } else { builder_append(&b, '\\', quote != 0); i++; }
            continue;
        }
        if (quote != '\'' && c == '$' && raw[i+1] == '(' && raw[i+2] == '(') {
            size_t end = find_arithmetic_end(raw, i+3);
            size_t start = i + 3;
            size_t exprlen = end > start ? end - start - 1 : 0;
            char *expr = strndup(raw + start, exprlen);
            int ok = 0;
            long long value = arithmetic_value(expr, &ok);
            char number[64];
            if (!ok) fprintf(stderr, "winksh: invalid arithmetic expression: %s\n", expr);
            snprintf(number, sizeof(number), "%lld", value);
            append_expansion(&b, fields, number, quote != 0);
            free(expr);
            i = end + 1;
            continue;
        }
        if (quote != '\'' && c == '$' && raw[i+1] == '(') {
            size_t end = find_command_end(raw, i+2);
            char *cmd = strndup(raw + i + 2, end - (i + 2));
            char *result = capture_command(cmd);
            append_expansion(&b, fields, result, quote != 0);
            free(cmd);
            free(result);
            i = raw[end] == ')' ? end + 1 : end;
            continue;
        }
        if (quote != '\'' && c == '`') {
            size_t end = i + 1;
            while (raw[end] && raw[end] != '`') {
                if (raw[end] == '\\' && raw[end+1]) end++;
                end++;
            }
            char *cmd = strndup(raw + i + 1, end - i - 1);
            char *result = capture_command(cmd);
            append_expansion(&b, fields, result, quote != 0);
            free(cmd);
            free(result);
            i = raw[end] == '`' ? end + 1 : end;
            continue;
        }
        if (quote != '\'' && c == '$') {
            char *value = NULL;
            size_t next = parse_parameter(raw, i, &value);
            append_expansion(&b, fields, value, quote != 0);
            free(value);
            i = next;
            continue;
        }
        if (!quote && c == '~' && (i == 0 || raw[i-1] == '=' || raw[i-1] == ':') && (raw[i+1] == '/' || raw[i+1] == 0)) {
            const char *home = getenv("HOME");
            if (home) append_expansion(&b, fields, home, 0);
            else builder_append(&b, c, 0);
            i++;
            continue;
        }
        builder_append(&b, c, quote != 0);
        i++;
    }
    builder_finish(&b, fields);
    builder_free(&b);
    return 0;
}

static char *capture_command(const char *command)
{
    int fds[2];
    if (pipe(fds) < 0) return xstrdup("");
    pid_t pid = fork();
    if (pid < 0) { close(fds[0]); close(fds[1]); return xstrdup(""); }
    if (pid == 0) {
        dup2(fds[1], STDOUT_FILENO);
        close(fds[0]);
        close(fds[1]);
        int status = execute_text(command);
        _exit(status & 255);
    }
    close(fds[1]);
    size_t cap = 256, len = 0;
    char *out = malloc(cap);
    if (!out) { close(fds[0]); return xstrdup(""); }
    for (;;) {
        if (len + 128 >= cap) { cap *= 2; out = xrealloc(out, cap); }
        ssize_t r = read(fds[0], out + len, cap - len - 1);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) break;
        len += (size_t)r;
    }
    close(fds[0]);
    int status;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    while (len && out[len-1] == '\n') len--;
    out[len] = 0;
    return out;
}

static void free_argv(char **argv, int argc)
{
    if (!argv) return;
    for (int i = 0; i < argc; i++) free(argv[i]);
    free(argv);
}

static char **expand_words(char **raw, size_t count, int *out_count)
{
    StringVec all = {0};
    for (size_t i = 0; i < count; i++) {
        StringVec one = {0};
        expand_word(raw[i], &one);
        for (size_t j = 0; j < one.n; j++) vec_push(&all, one.v[j]);
        vec_free(&one);
    }
    char **argv = calloc(all.n + 1, sizeof(char *));
    if (!argv) { perror("winksh"); exit(125); }
    for (size_t i = 0; i < all.n; i++) argv[i] = all.v[i];
    *out_count = (int)all.n;
    free(all.v);
    return argv;
}

typedef struct EnvBackup {
    char *name;
    char *value;
    int existed;
    struct EnvBackup *next;
} EnvBackup;

static int valid_identifier(const char *s)
{
    if (!s || !is_var_start(s[0])) return 0;
    for (size_t i = 1; s[i]; i++) if (!(isalnum((unsigned char)s[i]) || s[i] == '_')) return 0;
    return 1;
}

static void env_backup_set(EnvBackup **list, const char *name, const char *value)
{
    EnvBackup *b = calloc(1, sizeof(*b));
    if (!b) { perror("winksh"); exit(125); }
    b->name = xstrdup(name);
    const char *old = getenv(name);
    b->existed = old != NULL;
    b->value = old ? xstrdup(old) : NULL;
    b->next = *list;
    *list = b;
    if (setenv(name, value, 1) < 0) fprintf(stderr, "winksh: %s: %s\n", name, strerror(errno));
}

static void env_backup_restore(EnvBackup *list)
{
    while (list) {
        EnvBackup *next = list->next;
        if (list->existed) setenv(list->name, list->value, 1);
        else unsetenv(list->name);
        free(list->name);
        free(list->value);
        free(list);
        list = next;
    }
}

static void env_backup_discard(EnvBackup *list)
{
    while (list) {
        EnvBackup *next = list->next;
        free(list->name);
        free(list->value);
        free(list);
        list = next;
    }
}

static int path_search(const char *name, char *out, size_t outsz)
{
    if (strchr(name, '/')) {
        if (access(name, X_OK) == 0) { snprintf(out, outsz, "%s", name); return 1; }
        return 0;
    }
    const char *path = getenv("PATH");
    if (!path) path = "/bin:/sbin:/usr/bin:/usr/sbin";
    char *copy = xstrdup(path), *save = NULL;
    for (char *dir = strtok_r(copy, ":", &save); dir; dir = strtok_r(NULL, ":", &save)) {
        if (!*dir) dir = ".";
        if (snprintf(out, outsz, "%s/%s", dir, name) >= (int)outsz) continue;
        if (access(out, X_OK) == 0) { free(copy); return 1; }
    }
    free(copy);
    return 0;
}

static int builtin_test(int argc, char **argv)
{
    int n = argc - 1;
    char **a = argv + 1;
    int result = 1;
    if (n == 0) result = 1;
    else if (n == 1) result = a[0][0] ? 0 : 1;
    else if (n == 2) {
        if (!strcmp(a[0], "-n")) result = a[1][0] ? 0 : 1;
        else if (!strcmp(a[0], "-z")) result = a[1][0] ? 1 : 0;
        else if (!strcmp(a[0], "-e") || !strcmp(a[0], "-a")) result = access(a[1], F_OK) == 0 ? 0 : 1;
        else if (!strcmp(a[0], "-f")) { struct stat st; result = stat(a[1], &st) < 0 || !S_ISREG(st.st_mode); }
        else if (!strcmp(a[0], "-d")) { struct stat st; result = stat(a[1], &st) < 0 || !S_ISDIR(st.st_mode); }
        else if (!strcmp(a[0], "-r")) result = access(a[1], R_OK) != 0;
        else if (!strcmp(a[0], "-w")) result = access(a[1], W_OK) != 0;
        else if (!strcmp(a[0], "-x")) result = access(a[1], X_OK) != 0;
        else result = 1;
    } else if (n == 3) {
        if (!strcmp(a[1], "=" ) || !strcmp(a[1], "==")) result = strcmp(a[0], a[2]) != 0;
        else if (!strcmp(a[1], "!=")) result = strcmp(a[0], a[2]) == 0;
        else {
            char *e1, *e2;
            long long x = strtoll(a[0], &e1, 10), y = strtoll(a[2], &e2, 10);
            if (*e1 || *e2) result = 1;
            else if (!strcmp(a[1], "-eq")) result = x != y;
            else if (!strcmp(a[1], "-ne")) result = x == y;
            else if (!strcmp(a[1], "-lt")) result = x >= y;
            else if (!strcmp(a[1], "-le")) result = x > y;
            else if (!strcmp(a[1], "-gt")) result = x <= y;
            else if (!strcmp(a[1], "-ge")) result = x < y;
            else result = 1;
        }
    }
    return result;
}


static char *directory_stack[64];
static int directory_depth = 0;
static int builtin_jobs(int argc, char **argv);
static int builtin_kill(int argc, char **argv);
static int builtin_wait(int argc, char **argv);
static int builtin_job_control(int argc, char **argv, int foreground);

static int wink_tty_colors(void)
{
    const char *term = getenv("TERM");
    return isatty(STDOUT_FILENO) && !getenv("NO_COLOR") && (!term || strcmp(term, "dumb"));
}

static void wink_print_logo(void)
{
    int color = wink_tty_colors();
    if (color) fputs("\033[38;5;141m", stdout);
    puts("       ☆〜（ゝ。∂）");
    puts("     W I N K L I N U X C");
    if (color) fputs("\033[0m", stdout);
}

static int wink_doctor(void)
{
    struct utsname u;
    if (uname(&u) < 0) {
        perror("winkdoctor: uname");
        return 1;
    }
    printf("WinkLinuxC system check\n\n");
    printf("%-22s %s\n", "Architecture", u.machine);
    printf("%-22s %s\n", "Kernel", u.release);
    printf("%-22s %s\n", "Shell", VERSION);
    printf("%-22s %s\n", "/proc", access("/proc/self", F_OK) == 0 ? "available" : "missing");
    printf("%-22s %s\n", "/sys", access("/sys", F_OK) == 0 ? "available" : "missing");
    printf("%-22s %s\n", "/dev/urandom", access("/dev/urandom", R_OK) == 0 ? "available" : "missing");
    printf("%-22s %s\n", "/dev/tty", access("/dev/tty", R_OK | W_OK) == 0 ? "available" : "unavailable");
    printf("%-22s %s\n", "/bin/busybox", access("/bin/busybox", X_OK) == 0 ? "available" : "not installed");
    printf("%-22s %s\n", "setfont", path_search("setfont", (char[PATH_MAX]){0}, PATH_MAX) ? "available" : "not installed");
    return 0;
}

static int wink_run_utility(char *const args[])
{
    pid_t pid = fork();
    if (pid < 0) {
        perror("winksh: fork");
        return 1;
    }
    if (pid == 0) {
        execvp(args[0], args);
        fprintf(stderr, "winksh: %s: %s\n", args[0], strerror(errno));
        _exit(errno == ENOENT ? 127 : 126);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno == EINTR) continue;
        perror("winksh: waitpid");
        return 1;
    }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 1;
}

static int wink_font(int argc, char **argv)
{
    const char *dirs[] = {"/usr/share/consolefonts", "/usr/share/kbd/consolefonts"};
    if (argc == 1 || !strcmp(argv[1], "status")) {
        const char *tty = ttyname(STDIN_FILENO);
        if (!tty) puts("No controlling terminal detected.");
        else if (!strncmp(tty, "/dev/pts/", 9) || strstr(tty, "ttyS") || !strcmp(tty, "/dev/console")) {
            printf("Terminal: %s\n", tty);
            puts("The font is controlled by the host terminal or serial console.");
        } else {
            printf("Linux console: %s\n", tty);
            puts("Use 'winkfont list' to see installed console fonts.");
        }
        if (!path_search("setfont", (char[PATH_MAX]){0}, PATH_MAX))
            puts("setfont is not installed. Install the kbd utilities and console fonts to change the Linux console font.");
        return 0;
    }
    if (!strcmp(argv[1], "list")) {
        int found = 0;
        for (size_t d = 0; d < sizeof(dirs)/sizeof(dirs[0]); d++) {
            DIR *dir = opendir(dirs[d]);
            if (!dir) continue;
            struct dirent *entry;
            while ((entry = readdir(dir))) {
                size_t n = strlen(entry->d_name);
                if (n > 4 && (!strcmp(entry->d_name+n-4, ".psf") ||
                              (n > 7 && !strcmp(entry->d_name+n-7, ".psf.gz")) ||
                              (n > 5 && !strcmp(entry->d_name+n-5, ".psfu")) ||
                              (n > 8 && !strcmp(entry->d_name+n-8, ".psfu.gz")))) {
                    printf("%s/%s\n", dirs[d], entry->d_name);
                    found++;
                }
            }
            closedir(dir);
        }
        if (!found) puts("No console fonts found. Install a console-font package first.");
        return 0;
    }
    const char *font = argv[1];
    if (!strcmp(font, "apply")) {
        if (argc < 3) {
            fprintf(stderr, "usage: winkfont apply FONT\n");
            return 2;
        }
        font = argv[2];
    }
    char *args[4] = {"setfont", (char *)font, NULL, NULL};
    return wink_run_utility(args);
}

static int wink_theme(void)
{
    puts("WinkLinuxC terminal palette\n");
    if (wink_tty_colors()) {
        printf("\033[38;5;141m  WLC symbol  \033[0m purple\n");
        printf("\033[38;5;114m  username    \033[0m green\n");
        printf("\033[97m  root mark   \033[0m white\n");
        printf("\033[90m  directory   \033[0m grey\n");
    } else {
        puts("  WLC symbol  purple\n  username    green\n  root mark   white\n  directory   grey");
    }
    puts("\nSet NO_COLOR=1 to disable prompt colours.");
    return 0;
}

static int ttt_winner(const int board[9])
{
    static const int lines[8][3] = {
        {0,1,2},{3,4,5},{6,7,8},{0,3,6},
        {1,4,7},{2,5,8},{0,4,8},{2,4,6}
    };
    for (int i = 0; i < 8; i++) {
        int a = lines[i][0], b = lines[i][1], c = lines[i][2];
        if (board[a] && board[a] == board[b] && board[b] == board[c]) return board[a];
    }
    return 0;
}

static int ttt_minimax(int board[9], int machine_turn, int depth)
{
    int winner = ttt_winner(board);
    if (winner == 2) return 10 - depth;
    if (winner == 1) return depth - 10;
    int moves = 0;
    for (int i = 0; i < 9; i++) if (!board[i]) moves++;
    if (!moves) return 0;
    int best = machine_turn ? -100 : 100;
    for (int i = 0; i < 9; i++) {
        if (board[i]) continue;
        board[i] = machine_turn ? 2 : 1;
        int score = ttt_minimax(board, !machine_turn, depth + 1);
        board[i] = 0;
        if (machine_turn && score > best) best = score;
        if (!machine_turn && score < best) best = score;
    }
    return best;
}

static void ttt_draw(const int board[9])
{
    puts("\033[H\033[2J");
    puts("WINKLINUXC  |  TIC-TAC-TOE\n");
    for (int row = 0; row < 3; row++) {
        for (int col = 0; col < 3; col++) {
            int i = row * 3 + col;
            if (board[i] == 1) printf(" X ");
            else if (board[i] == 2) printf(" O ");
            else printf(" %d ", i + 1);
            if (col < 2) putchar('|');
        }
        putchar('\n');
        if (row < 2) puts("---+---+---");
    }
    puts("\nYou are X. The machine is O. Enter 1-9, or q to quit.\n");
}

static int wink_tictactoe(void)
{
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) {
        fprintf(stderr, "tictactoe: an interactive terminal is required\n");
        return 1;
    }
    int board[9] = {0};
    char line[64];
    for (;;) {
        ttt_draw(board);
        int winner = ttt_winner(board);
        if (winner) {
            puts(winner == 1 ? "You win." : "The machine wins.");
            break;
        }
        int empty = 0;
        for (int i = 0; i < 9; i++) if (!board[i]) empty++;
        if (!empty) {
            puts("It's a draw.");
            break;
        }
        fputs("Your move: ", stdout);
        fflush(stdout);
        if (!fgets(line, sizeof(line), stdin)) return 1;
        trim_newline(line);
        if (!strcmp(line, "q") || !strcmp(line, "quit")) break;
        char *end;
        long move = strtol(line, &end, 10);
        if (*end || move < 1 || move > 9 || board[move-1]) {
            puts("Choose an empty square from 1 to 9.");
            struct timespec pause = {.tv_sec = 0, .tv_nsec = 700000000};
            nanosleep(&pause, NULL);
            continue;
        }
        board[move-1] = 1;
        if (ttt_winner(board)) continue;
        empty = 0;
        for (int i = 0; i < 9; i++) if (!board[i]) empty++;
        if (!empty) continue;
        int best = -100;
        int choices[9], count = 0;
        for (int i = 0; i < 9; i++) {
            if (board[i]) continue;
            board[i] = 2;
            int score = ttt_minimax(board, 0, 1);
            board[i] = 0;
            if (score > best) { best = score; count = 0; }
            if (score == best) choices[count++] = i;
        }
        if (count) {
            unsigned int r = 0;
            secure_random((unsigned char *)&r, sizeof(r));
            board[choices[r % (unsigned int)count]] = 2;
        }
    }
    return 0;
}

static int pong_wait_key(int milliseconds)
{
    fd_set set;
    FD_ZERO(&set);
    FD_SET(STDIN_FILENO, &set);
    struct timeval tv;
    tv.tv_sec = milliseconds / 1000;
    tv.tv_usec = (milliseconds % 1000) * 1000;
    int r = select(STDIN_FILENO + 1, &set, NULL, NULL, &tv);
    if (r <= 0) return r;
    unsigned char c;
    if (read(STDIN_FILENO, &c, 1) != 1) return 0;
    if (c == 'q' || c == 'Q') return 'q';
    if (c == 'a' || c == 'A') return 'a';
    if (c == 'd' || c == 'D') return 'd';
    if (c == 27) {
        FD_ZERO(&set);
        FD_SET(STDIN_FILENO, &set);
        tv.tv_sec = 0;
        tv.tv_usec = 12000;
        if (select(STDIN_FILENO + 1, &set, NULL, NULL, &tv) <= 0) return 0;
        unsigned char seq[2];
        if (read(STDIN_FILENO, &seq[0], 1) != 1 || seq[0] != '[') return 0;
        if (read(STDIN_FILENO, &seq[1], 1) != 1) return 0;
        if (seq[1] == 'D') return 'a';
        if (seq[1] == 'C') return 'd';
    }
    return 0;
}

static void pong_draw(int width, int height, int paddle, int paddle_width, int ball_x, int ball_y, int score, int lives)
{
    printf("\033[H\033[2JWINKLINUXC  |  PONG                         SCORE %04d   LIVES %d\n", score, lives);
    putchar('+');
    for (int x = 0; x < width-2; x++) putchar('-');
    puts("+");
    int paddle_y = height - 2;
    for (int y = 1; y < height-1; y++) {
        putchar('|');
        for (int x = 1; x < width-1; x++) {
            if (x == ball_x && y == ball_y) fputs("\033[38;5;141mO\033[0m", stdout);
            else if (y == paddle_y && x >= paddle-paddle_width/2 && x <= paddle+paddle_width/2) fputs("\033[38;5;114m=\033[0m", stdout);
            else putchar(' ');
        }
        puts("|");
    }
    putchar('+');
    for (int x = 0; x < width-2; x++) putchar('-');
    puts("+");
    puts("Arrow keys or A/D move   Q quits");
    fflush(stdout);
}

static int wink_pong(void)
{
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) {
        fprintf(stderr, "pong: an interactive terminal is required\n");
        return 1;
    }
    struct termios oldt, raw;
    if (tcgetattr(STDIN_FILENO, &oldt) < 0) {
        perror("pong: terminal");
        return 1;
    }
    struct winsize ws;
    memset(&ws, 0, sizeof(ws));
    ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws);
    int width = ws.ws_col ? (int)ws.ws_col - 2 : 62;
    int height = ws.ws_row ? (int)ws.ws_row - 4 : 18;
    if (width > 78) width = 78;
    if (width < 34) width = 34;
    if (height > 22) height = 22;
    if (height < 12) height = 12;
    int paddle_width = 7;
    int paddle = width / 2;
    int score = 0, lives = 3;
    double ball_x = width / 2.0, ball_y = height - 4.0;
    double ball_dx = 0.43, ball_dy = -0.72;
    int running = 1;
    raw = oldt;
    raw.c_lflag &= (tcflag_t)~(ICANON | ECHO);
    raw.c_iflag &= (tcflag_t)~(IXON | ICRNL);
    raw.c_cc[VMIN] = 0;
    raw.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw) < 0) {
        perror("pong: terminal mode");
        return 1;
    }
    fputs("\033[?25l", stdout);
    interrupted = 0;
    while (running && lives > 0) {
        int key = pong_wait_key(45);
        if (interrupted) {
            interrupted = 0;
            break;
        }
        if (key == 'q') break;
        if (key == 'a' && paddle > 1 + paddle_width/2) paddle--;
        if (key == 'd' && paddle < width - 2 - paddle_width/2) paddle++;
        ball_x += ball_dx;
        ball_y += ball_dy;
        if (ball_x <= 1) { ball_x = 1; ball_dx = -ball_dx; }
        if (ball_x >= width-2) { ball_x = width-2; ball_dx = -ball_dx; }
        if (ball_y <= 1) { ball_y = 1; ball_dy = -ball_dy; }
        int paddle_y = height - 2;
        if (ball_dy > 0 && ball_y >= paddle_y) {
            int bx = (int)(ball_x + 0.5);
            if (bx >= paddle-paddle_width/2 && bx <= paddle+paddle_width/2) {
                double offset = (ball_x - paddle) / (paddle_width / 2.0);
                ball_y = paddle_y - 0.2;
                ball_dy = -0.78;
                ball_dx = offset * 0.72;
                score += 10;
            } else {
                lives--;
                ball_x = width / 2.0;
                ball_y = height - 4.0;
                ball_dx = (score & 1) ? -0.43 : 0.43;
                ball_dy = -0.72;
            }
        }
        pong_draw(width, height, paddle, paddle_width, (int)(ball_x + 0.5), (int)(ball_y + 0.5), score, lives);
    }
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
    fputs("\033[?25h\033[0m\n", stdout);
    if (lives == 0) printf("Game over. Final score: %d\n", score);
    else printf("Pong ended. Final score: %d\n", score);
    return 0;
}

static int wink_calc(int argc, char **argv)
{
    if (argc < 2) {
        puts("usage: winkcalc EXPRESSION");
        return 2;
    }
    size_t n = 1;
    for (int i = 1; i < argc; i++) n += strlen(argv[i]) + 1;
    char *expression = calloc(1, n);
    if (!expression) return 125;
    for (int i = 1; i < argc; i++) {
        if (i > 1) strcat(expression, " ");
        strcat(expression, argv[i]);
    }
    int ok = 0;
    long long value = arithmetic_value(expression, &ok);
    if (ok) printf("%lld\n", value);
    else fprintf(stderr, "winkcalc: invalid expression: %s\n", expression);
    free(expression);
    return ok ? 0 : 2;
}

static int wink_time(void)
{
    time_t now = time(NULL);
    struct tm tmv;
    char out[128];
    if (!localtime_r(&now, &tmv) || !strftime(out, sizeof(out), "%A, %d %B %Y  %H:%M:%S %Z", &tmv)) return 1;
    puts(out);
    return 0;
}


static int getopts_offset = 1;
static int getopts_last_optind = 1;
static int getopts_started = 0;

static int builtin_getopts(int argc, char **argv)
{
    if (argc < 3 || !valid_identifier(argv[2])) {
        fprintf(stderr, "usage: getopts optstring name [argument ...]\n");
        return 2;
    }
    const char *option_string = argv[1];
    int silent = option_string[0] == ':';
    if (silent) option_string++;
    const char *index_text = getenv("OPTIND");
    char *index_end = NULL;
    long optind_value = index_text ? strtol(index_text, &index_end, 10) : 1;
    if (!index_text || !*index_text || !index_end || *index_end || optind_value < 1 || optind_value > INT_MAX) optind_value = 1;
    if (!getopts_started || optind_value != getopts_last_optind) getopts_offset = 1;
    getopts_started = 1;
    int supplied = argc > 3;
    int count = supplied ? argc - 3 : positional_count;
    char **args = supplied ? argv + 3 : positional;
    int index = (int)optind_value - 1;
    if (index >= count || !args[index] || args[index][0] != '-' || !args[index][1] || !strcmp(args[index], "--")) {
        if (index < count && args[index] && !strcmp(args[index], "--")) index++;
        optind_value = (long)index + 1;
        setenv("OPTIND", "", 1);
        char number[32];
        snprintf(number, sizeof(number), "%ld", optind_value);
        setenv("OPTIND", number, 1);
        setenv(argv[2], "?", 1);
        unsetenv("OPTARG");
        getopts_offset = 1;
        getopts_last_optind = (int)optind_value;
        return 1;
    }
    const char *current = args[index];
    size_t length = strlen(current);
    if (getopts_offset < 1 || (size_t)getopts_offset >= length) getopts_offset = 1;
    char option = current[getopts_offset++];
    const char *found = strchr(option_string, option);
    int wants_argument = found && found[1] == ':';
    int result_code = 0;
    char value[2] = {option, 0};
    if (!found || option == ':') {
        value[0] = '?';
        if (!silent) fprintf(stderr, "winksh: %s: illegal option -- %c\n", argv[2], option);
        unsetenv("OPTARG");
        if ((size_t)getopts_offset >= length) {
            getopts_offset = 1;
            index++;
        }
    } else if (wants_argument) {
        if ((size_t)getopts_offset < length) {
            setenv("OPTARG", current + getopts_offset, 1);
            getopts_offset = 1;
            index++;
        } else if (index + 1 < count) {
            setenv("OPTARG", args[index+1], 1);
            index += 2;
            getopts_offset = 1;
        } else {
            value[0] = silent ? ':' : '?';
            if (silent) {
                char missing[2] = {option, 0};
                setenv("OPTARG", missing, 1);
            } else {
                fprintf(stderr, "winksh: %s: option requires an argument -- %c\n", argv[2], option);
                unsetenv("OPTARG");
            }
            getopts_offset = 1;
            index++;
        }
    } else {
        unsetenv("OPTARG");
        if ((size_t)getopts_offset >= length) {
            getopts_offset = 1;
            index++;
        }
    }
    optind_value = (long)index + 1;
    char number[32];
    snprintf(number, sizeof(number), "%ld", optind_value);
    setenv("OPTIND", number, 1);
    setenv(argv[2], value, 1);
    getopts_last_optind = (int)optind_value;
    return result_code;
}

typedef struct {
    char option;
    int resource;
    const char *name;
    unsigned long long divisor;
} WinkLimit;

static const WinkLimit wink_limits[] = {
    {'c', RLIMIT_CORE, "core file size", 512},
    {'d', RLIMIT_DATA, "data segment size", 1},
    {'f', RLIMIT_FSIZE, "file size", 512},
    {'l', RLIMIT_MEMLOCK, "locked memory", 1},
    {'m', RLIMIT_RSS, "resident set size", 1},
    {'n', RLIMIT_NOFILE, "open files", 1},
    {'s', RLIMIT_STACK, "stack size", 1},
    {'t', RLIMIT_CPU, "cpu time", 1},
#ifdef RLIMIT_NPROC
    {'u', RLIMIT_NPROC, "user processes", 1},
#endif
#ifdef RLIMIT_AS
    {'v', RLIMIT_AS, "virtual memory", 1},
#endif
    {0, 0, NULL, 0}
};

static int print_limit_value(rlim_t value, unsigned long long divisor)
{
    if (value == RLIM_INFINITY) fputs("unlimited", stdout);
    else printf("%llu", (unsigned long long)value / divisor);
    return 0;
}

static int builtin_ulimit(int argc, char **argv)
{
    int hard = 0, soft = 0, all = 0;
    char selected = 'f';
    int i = 1;
    for (; i < argc && argv[i][0] == '-' && argv[i][1]; i++) {
        for (size_t j = 1; argv[i][j]; j++) {
            char option = argv[i][j];
            if (option == 'H') hard = 1;
            else if (option == 'S') soft = 1;
            else if (option == 'a') all = 1;
            else if (strchr("cdf lmn stuv", option) && option != ' ') selected = option;
            else {
                fprintf(stderr, "ulimit: invalid option -- %c\n", option);
                return 2;
            }
        }
    }
    if (!hard && !soft) soft = 1;
    if (all) {
        for (const WinkLimit *limit = wink_limits; limit->name; limit++) {
            struct rlimit current;
            if (getrlimit(limit->resource, &current) < 0) continue;
            printf("%-22s ", limit->name);
            print_limit_value(current.rlim_cur, limit->divisor);
            if (hard) { fputs(" / ", stdout); print_limit_value(current.rlim_max, limit->divisor); }
            putchar('\n');
        }
        return 0;
    }
    const WinkLimit *limit = NULL;
    for (const WinkLimit *candidate = wink_limits; candidate->name; candidate++)
        if (candidate->option == selected) { limit = candidate; break; }
    if (!limit) {
        fprintf(stderr, "ulimit: unsupported resource option -- %c\n", selected);
        return 2;
    }
    struct rlimit current;
    if (getrlimit(limit->resource, &current) < 0) { perror("ulimit: getrlimit"); return 1; }
    if (i >= argc) {
        if (hard && !soft) print_limit_value(current.rlim_max, limit->divisor);
        else print_limit_value(current.rlim_cur, limit->divisor);
        putchar('\n');
        return 0;
    }
    rlim_t value;
    if (!strcmp(argv[i], "unlimited")) value = RLIM_INFINITY;
    else {
        char *end;
        errno = 0;
        unsigned long long parsed = strtoull(argv[i], &end, 10);
        if (errno || !*argv[i] || *end || parsed > (unsigned long long)RLIM_INFINITY / limit->divisor) {
            fprintf(stderr, "ulimit: invalid limit: %s\n", argv[i]);
            return 2;
        }
        value = (rlim_t)(parsed * limit->divisor);
    }
    if (hard) current.rlim_max = value;
    if (soft) current.rlim_cur = value;
    if (setrlimit(limit->resource, &current) < 0) { perror("ulimit: setrlimit"); return 1; }
    return 0;
}

static int builtin_times(void)
{
    struct tms usage;
    if (times(&usage) == (clock_t)-1) { perror("times"); return 1; }
    long ticks = sysconf(_SC_CLK_TCK);
    if (ticks <= 0) ticks = 100;
    printf("%ldm%05.2fs %ldm%05.2fs\n",
           (long)(usage.tms_utime / ticks / 60), (double)(usage.tms_utime % (ticks * 60)) / ticks,
           (long)(usage.tms_stime / ticks / 60), (double)(usage.tms_stime % (ticks * 60)) / ticks);
    printf("%ldm%05.2fs %ldm%05.2fs\n",
           (long)(usage.tms_cutime / ticks / 60), (double)(usage.tms_cutime % (ticks * 60)) / ticks,
           (long)(usage.tms_cstime / ticks / 60), (double)(usage.tms_cstime % (ticks * 60)) / ticks);
    return 0;
}

#define WINKFETCH_DEFAULT_LOGO_PATH "/usr/share/winklinuxc/logo.txt"
#define WINKFETCH_LOGO_LINE_COUNT 96
#define WINKFETCH_LOGO_LINE_LENGTH 512
#define WINKFETCH_INFO_COUNT 21
#define WINKFETCH_INFO_VALUE_LENGTH 320
#define WINKFETCH_COLOR_RESET "\033[0m"
#define WINKFETCH_PURPLE "\033[1;35m"
#define WINKFETCH_GREEN "\033[1;32m"
#define WINKFETCH_WHITE "\033[1;37m"
#define WINKFETCH_GREY "\033[37m"

struct WinkfetchInfoLine {
    const char *label;
    char value[WINKFETCH_INFO_VALUE_LENGTH];
};

static int winkfetch_use_color = 1;
static char winkfetch_logo_lines[WINKFETCH_LOGO_LINE_COUNT][WINKFETCH_LOGO_LINE_LENGTH];
static size_t winkfetch_logo_count;
static size_t winkfetch_logo_width;

static void winkfetch_trim(char *text)
{
    size_t length = strlen(text);

    while (length > 0 && (text[length - 1] == '\n' || text[length - 1] == '\r' || text[length - 1] == ' ' || text[length - 1] == '\t')) {
        text[--length] = '\0';
    }

    size_t start = 0;
    while (text[start] == ' ' || text[start] == '\t') {
        start++;
    }

    if (start > 0) {
        memmove(text, text + start, strlen(text + start) + 1);
    }
}

static int winkfetch_read_first_line(const char *path, char *buffer, size_t size)
{
    FILE *file = fopen(path, "r");
    if (file == NULL) {
        return -1;
    }

    if (fgets(buffer, (int)size, file) == NULL) {
        fclose(file);
        return -1;
    }

    fclose(file);
    winkfetch_trim(buffer);
    return 0;
}

static int winkfetch_read_number_kb(const char *key, unsigned long long *result)
{
    FILE *file = fopen("/proc/meminfo", "r");
    if (file == NULL) {
        return -1;
    }

    char line[256];
    size_t key_length = strlen(key);
    int found = -1;

    while (fgets(line, sizeof(line), file) != NULL) {
        if (strncmp(line, key, key_length) == 0) {
            unsigned long long value = 0;
            if (sscanf(line + key_length, "%llu", &value) == 1) {
                *result = value;
                found = 0;
            }
            break;
        }
    }

    fclose(file);
    return found;
}

static void winkfetch_human_size(unsigned long long bytes, char *output, size_t size)
{
    static const char *units[] = {"B", "KiB", "MiB", "GiB", "TiB", "PiB"};
    double value = (double)bytes;
    size_t unit = 0;

    while (value >= 1024.0 && unit < sizeof(units) / sizeof(units[0]) - 1) {
        value /= 1024.0;
        unit++;
    }

    if (unit == 0) {
        snprintf(output, size, "%llu %s", bytes, units[unit]);
    } else {
        snprintf(output, size, "%.1f %s", value, units[unit]);
    }
}

static size_t winkfetch_visible_width(const char *text)
{
    size_t width = 0;
    const unsigned char *cursor = (const unsigned char *)text;

    while (*cursor != '\0') {
        if (*cursor == '\033') {
            cursor++;
            if (*cursor == '[') {
                cursor++;
                while (*cursor != '\0' && !(*cursor >= '@' && *cursor <= '~')) {
                    cursor++;
                }
                if (*cursor != '\0') {
                    cursor++;
                }
            }
            continue;
        }

        if ((*cursor & 0xc0U) != 0x80U) {
            width++;
        }
        cursor++;
    }

    return width;
}

static void winkfetch_remove_line_ending(char *line)
{
    size_t length = strlen(line);
    while (length > 0 && (line[length - 1] == '\n' || line[length - 1] == '\r')) {
        line[--length] = '\0';
    }
}

static int winkfetch_load_logo(const char *path)
{
    FILE *file = fopen(path, "r");
    if (file == NULL) {
        fprintf(stderr, "winkfetch: cannot open logo file: %s\n", path);
        return -1;
    }

    winkfetch_logo_count = 0;
    winkfetch_logo_width = 0;

    while (winkfetch_logo_count < WINKFETCH_LOGO_LINE_COUNT && fgets(winkfetch_logo_lines[winkfetch_logo_count], WINKFETCH_LOGO_LINE_LENGTH, file) != NULL) {
        winkfetch_remove_line_ending(winkfetch_logo_lines[winkfetch_logo_count]);
        size_t width = winkfetch_visible_width(winkfetch_logo_lines[winkfetch_logo_count]);
        if (width > winkfetch_logo_width) {
            winkfetch_logo_width = width;
        }
        winkfetch_logo_count++;
    }

    fclose(file);
    return 0;
}

static void winkfetch_set_info(struct WinkfetchInfoLine *info, size_t index, const char *label, const char *value)
{
    if (index >= WINKFETCH_INFO_COUNT) {
        return;
    }

    info[index].label = label;
    snprintf(info[index].value, sizeof(info[index].value), "%s", value != NULL && value[0] != '\0' ? value : "Unknown");
}

static void winkfetch_get_os_name(char *output, size_t size)
{
    FILE *file = fopen("/etc/os-release", "r");
    if (file == NULL) {
        snprintf(output, size, "WinkLinuxC 1.0b");
        return;
    }

    char line[512];
    output[0] = '\0';

    while (fgets(line, sizeof(line), file) != NULL) {
        if (strncmp(line, "PRETTY_NAME=", 12) == 0) {
            char *value = line + 12;
            winkfetch_trim(value);
            size_t length = strlen(value);
            if (length >= 2 && ((value[0] == '"' && value[length - 1] == '"') || (value[0] == '\'' && value[length - 1] == '\''))) {
                value[length - 1] = '\0';
                value++;
            }
            snprintf(output, size, "%.*s", size > 0 ? (int)size - 1 : 0, value);
            break;
        }
    }

    fclose(file);
    if (output[0] == '\0') {
        snprintf(output, size, "WinkLinuxC 1.0b");
    }
}

static const char *winkfetch_arm_cpu_name(const char *implementer, const char *part)
{
    if (implementer == NULL || part == NULL) return NULL;
    if (strcmp(implementer, "0x41") == 0) {
        if (strcmp(part, "0xd03") == 0) return "ARM Cortex-A53";
        if (strcmp(part, "0xd04") == 0) return "ARM Cortex-A35";
        if (strcmp(part, "0xd05") == 0) return "ARM Cortex-A55";
        if (strcmp(part, "0xd07") == 0) return "ARM Cortex-A57";
        if (strcmp(part, "0xd08") == 0) return "ARM Cortex-A72";
        if (strcmp(part, "0xd09") == 0) return "ARM Cortex-A73";
        if (strcmp(part, "0xd0a") == 0) return "ARM Cortex-A75";
        if (strcmp(part, "0xd0b") == 0) return "ARM Cortex-A76";
        if (strcmp(part, "0xd0d") == 0) return "ARM Cortex-A77";
        if (strcmp(part, "0xd41") == 0) return "ARM Cortex-A78";
        if (strcmp(part, "0xd44") == 0) return "ARM Cortex-X1";
        if (strcmp(part, "0xd46") == 0) return "ARM Cortex-A510";
        if (strcmp(part, "0xd47") == 0) return "ARM Cortex-A710";
        if (strcmp(part, "0xd48") == 0) return "ARM Cortex-X2";
        if (strcmp(part, "0xd4e") == 0) return "ARM Cortex-X3";
    }
    if (strcmp(implementer, "0x61") == 0) return "Apple-designed ARM CPU";
    if (strcmp(implementer, "0x42") == 0) return "Broadcom ARM CPU";
    if (strcmp(implementer, "0x43") == 0) return "Cavium ARM CPU";
    if (strcmp(implementer, "0x51") == 0) return "Qualcomm ARM CPU";
    if (strcmp(implementer, "0x53") == 0) return "Samsung ARM CPU";
    return NULL;
}

static void winkfetch_get_cpu_name(char *output, size_t size)
{
    FILE *file = fopen("/proc/cpuinfo", "r");
    char line[512];
    char implementer[32] = "";
    char part[32] = "";
    char vendor[64] = "";
    char architecture[64] = "";
    int found = 0;
    snprintf(output, size, "Unknown processor");
    if (file == NULL) return;
    while (fgets(line, sizeof(line), file) != NULL) {
        char *colon = strchr(line, ':');
        if (colon == NULL) continue;
        *colon = '\0';
        char *key = line;
        char *value = colon + 1;
        winkfetch_trim(key);
        winkfetch_trim(value);
        int numeric_value = value[0] != '\0';
        for (size_t j = 0; value[j] != '\0'; j++) {
            if (!isdigit((unsigned char)value[j])) {
                numeric_value = 0;
                break;
            }
        }
        if (!found && (strcasecmp(key, "model name") == 0 || (strcasecmp(key, "Processor") == 0 && !numeric_value) || strcasecmp(key, "Hardware") == 0 || strcasecmp(key, "cpu model") == 0 || (strcasecmp(key, "Model") == 0 && !numeric_value))) {
            snprintf(output, size, "%s", value);
            found = value[0] != '\0';
        }
        if (strcasecmp(key, "CPU implementer") == 0) snprintf(implementer, sizeof(implementer), "%s", value);
        else if (strcasecmp(key, "CPU part") == 0) snprintf(part, sizeof(part), "%s", value);
        else if (strcasecmp(key, "vendor_id") == 0) snprintf(vendor, sizeof(vendor), "%s", value);
        else if (strcasecmp(key, "architecture") == 0) snprintf(architecture, sizeof(architecture), "%s", value);
    }
    fclose(file);
    if (found) return;
    const char *arm = winkfetch_arm_cpu_name(implementer, part);
    if (arm != NULL) snprintf(output, size, "%s", arm);
    else if (strcasecmp(vendor, "GenuineIntel") == 0) snprintf(output, size, "Intel x86_64 processor");
    else if (strcasecmp(vendor, "AuthenticAMD") == 0) snprintf(output, size, "AMD x86_64 processor");
    else if (architecture[0] != '\0') snprintf(output, size, "%s processor", architecture);
    else snprintf(output, size, "%s processor", sizeof(void *) == 8 ? "64-bit" : "32-bit");
}
static void winkfetch_get_host_name(char *output, size_t size)
{
    if (gethostname(output, size) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }
    output[size - 1] = '\0';
    winkfetch_trim(output);
    if (output[0] == '\0') snprintf(output, size, "Unknown");
}

static void winkfetch_get_uptime(char *output, size_t size)
{
    FILE *file = fopen("/proc/uptime", "r");
    double seconds = 0.0;

    if (file == NULL || fscanf(file, "%lf", &seconds) != 1) {
        if (file != NULL) {
            fclose(file);
        }
        snprintf(output, size, "Unknown");
        return;
    }

    fclose(file);

    unsigned long long total = seconds > 0.0 ? (unsigned long long)seconds : 0;
    unsigned long long days = total / 86400ULL;
    unsigned long long hours = (total % 86400ULL) / 3600ULL;
    unsigned long long minutes = (total % 3600ULL) / 60ULL;

    if (days > 0) {
        snprintf(output, size, "%llud %lluh %llum", days, hours, minutes);
    } else if (hours > 0) {
        snprintf(output, size, "%lluh %llum", hours, minutes);
    } else {
        snprintf(output, size, "%llum", minutes);
    }
}

static unsigned long winkfetch_count_packages(void)
{
    FILE *file = fopen("/lib/apk/db/installed", "r");
    if (file != NULL) {
        unsigned long count = 0;
        char line[512];
        while (fgets(line, sizeof(line), file) != NULL) {
            if (strncmp(line, "P:", 2) == 0) {
                count++;
            }
        }
        fclose(file);
        return count;
    }

    file = fopen("/var/lib/dpkg/status", "r");
    if (file != NULL) {
        unsigned long count = 0;
        char line[512];
        int installed = 0;
        while (fgets(line, sizeof(line), file) != NULL) {
            if (strncmp(line, "Status: install ok installed", 28) == 0) {
                installed = 1;
            } else if (line[0] == '\n' && installed) {
                count++;
                installed = 0;
            }
        }
        if (installed) {
            count++;
        }
        fclose(file);
        return count;
    }

    DIR *directory = opendir("/var/lib/pacman/local");
    if (directory != NULL) {
        unsigned long count = 0;
        struct dirent *entry;
        while ((entry = readdir(directory)) != NULL) {
            if (entry->d_name[0] != '.') {
                count++;
            }
        }
        closedir(directory);
        return count;
    }

    return 0;
}

static void winkfetch_get_memory(char *output, size_t size)
{
    unsigned long long total = 0;
    unsigned long long available = 0;

    if (winkfetch_read_number_kb("MemTotal:", &total) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }
    if (winkfetch_read_number_kb("MemAvailable:", &available) != 0) {
        unsigned long long free_kb = 0, buffers_kb = 0, cached_kb = 0, reclaimable_kb = 0, shared_kb = 0;
        winkfetch_read_number_kb("MemFree:", &free_kb);
        winkfetch_read_number_kb("Buffers:", &buffers_kb);
        winkfetch_read_number_kb("Cached:", &cached_kb);
        winkfetch_read_number_kb("SReclaimable:", &reclaimable_kb);
        winkfetch_read_number_kb("Shmem:", &shared_kb);
        available = free_kb + buffers_kb + cached_kb + reclaimable_kb;
        available = available > shared_kb ? available - shared_kb : 0;
    }
    if (available > total) available = total;
    unsigned long long total_bytes = total * 1024ULL;
    unsigned long long used_bytes = total > available ? (total - available) * 1024ULL : 0;
    char used[48];
    char full[48];
    winkfetch_human_size(used_bytes, used, sizeof(used));
    winkfetch_human_size(total_bytes, full, sizeof(full));
    snprintf(output, size, "%s / %s", used, full);
}

static void winkfetch_get_swap(char *output, size_t size)
{
    unsigned long long total = 0;
    unsigned long long free_space = 0;

    if (winkfetch_read_number_kb("SwapTotal:", &total) != 0 || winkfetch_read_number_kb("SwapFree:", &free_space) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    if (total == 0) {
        snprintf(output, size, "Disabled");
        return;
    }
    char used[48];
    char full[48];
    winkfetch_human_size((total > free_space ? total - free_space : 0) * 1024ULL, used, sizeof(used));
    winkfetch_human_size(total * 1024ULL, full, sizeof(full));
    snprintf(output, size, "%s / %s", used, full);
}

static void winkfetch_get_disk(char *output, size_t size)
{
    struct statvfs stats;
    if (statvfs("/", &stats) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    unsigned long long total = (unsigned long long)stats.f_blocks * stats.f_frsize;
    unsigned long long available = (unsigned long long)stats.f_bavail * stats.f_frsize;
    unsigned long long used = total > available ? total - available : 0;
    char used_text[48];
    char total_text[48];
    winkfetch_human_size(used, used_text, sizeof(used_text));
    winkfetch_human_size(total, total_text, sizeof(total_text));
    snprintf(output, size, "%s / %s", used_text, total_text);
}

static void winkfetch_get_local_ip(char *output, size_t size)
{
    struct ifaddrs *interfaces = NULL;
    if (getifaddrs(&interfaces) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    output[0] = '\0';

    for (struct ifaddrs *entry = interfaces; entry != NULL; entry = entry->ifa_next) {
        if (entry->ifa_addr == NULL || entry->ifa_addr->sa_family != AF_INET || (entry->ifa_flags & IFF_LOOPBACK) != 0) {
            continue;
        }

        struct sockaddr_in *address = (struct sockaddr_in *)entry->ifa_addr;
        if (inet_ntop(AF_INET, &address->sin_addr, output, (socklen_t)size) != NULL) {
            break;
        }
    }

    freeifaddrs(interfaces);

    if (output[0] == '\0') {
        snprintf(output, size, "Not connected");
    }
}

static const char *winkfetch_gpu_vendor(const char *vendor)
{
    if (strcmp(vendor, "0x10de") == 0) return "NVIDIA";
    if (strcmp(vendor, "0x1002") == 0) return "AMD";
    if (strcmp(vendor, "0x8086") == 0) return "Intel";
    if (strcmp(vendor, "0x106b") == 0) return "Apple";
    if (strcmp(vendor, "0x13b5") == 0) return "ARM";
    if (strcmp(vendor, "0x5143") == 0) return "Qualcomm";
    if (strcmp(vendor, "0x1234") == 0) return "QEMU";
    if (strcmp(vendor, "0x1af4") == 0) return "VirtIO";
    return "Unknown vendor";
}

static void winkfetch_append_gpu(char *output, size_t size, const char *vendor, const char *device, const char *fallback)
{
    size_t used = strlen(output);
    if (used >= size) return;
    if (used > 0) {
        snprintf(output + used, size - used, "; ");
        used = strlen(output);
    }
    if (used >= size) return;
    if (vendor[0] != '\0') snprintf(output + used, size - used, "%s (%s)", winkfetch_gpu_vendor(vendor), device[0] ? device : "device id unavailable");
    else snprintf(output + used, size - used, "%s", fallback);
}

static void winkfetch_get_gpu(char *output, size_t size)
{
    DIR *directory = opendir("/sys/class/drm");
    struct dirent *entry;
    int found = 0;
    output[0] = '\0';
    if (directory != NULL) {
        while ((entry = readdir(directory)) != NULL) {
            if (strncmp(entry->d_name, "card", 4) != 0 || entry->d_name[4] < '0' || entry->d_name[4] > '9' || entry->d_name[5] != '\0') continue;
            char path[PATH_MAX], vendor[64] = "", device[64] = "";
            snprintf(path, sizeof(path), "/sys/class/drm/%s/device/vendor", entry->d_name);
            winkfetch_read_first_line(path, vendor, sizeof(vendor));
            snprintf(path, sizeof(path), "/sys/class/drm/%s/device/device", entry->d_name);
            winkfetch_read_first_line(path, device, sizeof(device));
            winkfetch_append_gpu(output, size, vendor, device, entry->d_name);
            found++;
        }
        closedir(directory);
    }
    if (found == 0) {
        directory = opendir("/sys/bus/pci/devices");
        if (directory != NULL) {
            while ((entry = readdir(directory)) != NULL) {
                if (entry->d_name[0] == '.') continue;
                char path[PATH_MAX], class_text[64] = "", vendor[64] = "", device[64] = "";
                unsigned int class_code = 0;
                snprintf(path, sizeof(path), "/sys/bus/pci/devices/%s/class", entry->d_name);
                if (winkfetch_read_first_line(path, class_text, sizeof(class_text)) != 0 || sscanf(class_text, "%x", &class_code) != 1 || (class_code >> 16) != 0x03) continue;
                snprintf(path, sizeof(path), "/sys/bus/pci/devices/%s/vendor", entry->d_name);
                winkfetch_read_first_line(path, vendor, sizeof(vendor));
                snprintf(path, sizeof(path), "/sys/bus/pci/devices/%s/device", entry->d_name);
                winkfetch_read_first_line(path, device, sizeof(device));
                winkfetch_append_gpu(output, size, vendor, device, "PCI display controller");
                found++;
                if (found == 3) break;
            }
            closedir(directory);
        }
    }
    if (found == 0) snprintf(output, size, "No display device exposed");
}
static void winkfetch_get_cpu_cores(char *output, size_t size)
{
    long count = sysconf(_SC_NPROCESSORS_ONLN);
    if (count < 1) count = sysconf(_SC_NPROCESSORS_CONF);
    if (count < 1) snprintf(output, size, "Unknown");
    else snprintf(output, size, "%ld online", count);
}

static void winkfetch_get_motherboard(char *output, size_t size)
{
    char vendor[128] = "";
    char model[256] = "";
    winkfetch_read_first_line("/sys/class/dmi/id/board_vendor", vendor, sizeof(vendor));
    winkfetch_read_first_line("/sys/class/dmi/id/board_name", model, sizeof(model));
    if (model[0] == '\0') winkfetch_read_first_line("/sys/devices/virtual/dmi/id/product_name", model, sizeof(model));
    if (vendor[0] && model[0]) snprintf(output, size, "%s %s", vendor, model);
    else if (model[0]) snprintf(output, size, "%s", model);
    else snprintf(output, size, "Not exposed by firmware");
}

static void winkfetch_get_storage(char *output, size_t size)
{
    DIR *directory = opendir("/sys/block");
    struct dirent *entry;
    int found = 0;
    output[0] = '\0';
    if (directory == NULL) {
        snprintf(output, size, "Not available");
        return;
    }
    while ((entry = readdir(directory)) != NULL) {
        const char *name = entry->d_name;
        if (name[0] == '.' || strncmp(name, "loop", 4) == 0 || strncmp(name, "ram", 3) == 0 || strncmp(name, "zram", 4) == 0 || strncmp(name, "fd", 2) == 0) continue;
        char path[PATH_MAX];
        char sectors_text[64] = "0";
        char rotational[16] = "";
        snprintf(path, sizeof(path), "/sys/block/%s/size", name);
        winkfetch_read_first_line(path, sectors_text, sizeof(sectors_text));
        unsigned long long sectors = strtoull(sectors_text, NULL, 10);
        if (sectors == 0) continue;
        unsigned long long bytes = sectors * 512ULL;
        char capacity[48];
        winkfetch_human_size(bytes, capacity, sizeof(capacity));
        snprintf(path, sizeof(path), "/sys/block/%s/queue/rotational", name);
        winkfetch_read_first_line(path, rotational, sizeof(rotational));
        const char *kind = strncmp(name, "nvme", 4) == 0 ? "NVMe" : strncmp(name, "mmcblk", 6) == 0 ? "eMMC" : strcmp(rotational, "1") == 0 ? "HDD" : "SSD/virtual";
        size_t used = strlen(output);
        if (used < size) snprintf(output + used, size - used, "%s%s (%s, %s)", found ? ", " : "", name, capacity, kind);
        found++;
        if (found == 3) break;
    }
    closedir(directory);
    if (!found) snprintf(output, size, "No physical disks detected");
}

static void winkfetch_get_terminal_path(char *output, size_t size)
{
    const char *name = ttyname(STDOUT_FILENO);
    if (name == NULL) name = ttyname(STDIN_FILENO);
    if (name == NULL) name = ttyname(STDERR_FILENO);
    snprintf(output, size, "%s", name != NULL ? name : "Not attached to a TTY");
}

static void winkfetch_get_load_average(char *output, size_t size)
{
    FILE *file = fopen("/proc/loadavg", "r");
    if (file == NULL || fscanf(file, "%127s", output) != 1) {
        if (file != NULL) fclose(file);
        snprintf(output, size, "Not available");
        return;
    }
    fclose(file);
}

static void winkfetch_collect_info(struct WinkfetchInfoLine *info)
{
    struct utsname system;
    char buffer[WINKFETCH_INFO_VALUE_LENGTH];
    char os[WINKFETCH_INFO_VALUE_LENGTH];
    char host[WINKFETCH_INFO_VALUE_LENGTH];
    char cpu[WINKFETCH_INFO_VALUE_LENGTH];
    char version[WINKFETCH_INFO_VALUE_LENGTH];
    char session[WINKFETCH_INFO_VALUE_LENGTH];
    char board[WINKFETCH_INFO_VALUE_LENGTH];
    char cores[WINKFETCH_INFO_VALUE_LENGTH];
    char storage[WINKFETCH_INFO_VALUE_LENGTH];
    char terminal_path[WINKFETCH_INFO_VALUE_LENGTH];
    char load[WINKFETCH_INFO_VALUE_LENGTH];
    unsigned long packages = winkfetch_count_packages();
    size_t index = 0;
    winkfetch_get_os_name(os, sizeof(os));
    winkfetch_get_host_name(host, sizeof(host));
    winkfetch_get_cpu_name(cpu, sizeof(cpu));
    winkfetch_get_motherboard(board, sizeof(board));
    winkfetch_get_cpu_cores(cores, sizeof(cores));
    winkfetch_get_storage(storage, sizeof(storage));
    winkfetch_get_terminal_path(terminal_path, sizeof(terminal_path));
    winkfetch_get_load_average(load, sizeof(load));
    winkfetch_set_info(info, index++, "OS:", os);
    winkfetch_set_info(info, index++, "Host:", host);
    if (uname(&system) == 0) {
        snprintf(version, sizeof(version), "%s", system.release);
        winkfetch_set_info(info, index++, "Kernel:", version);
        winkfetch_set_info(info, index++, "Arch:", system.machine);
    } else {
        winkfetch_set_info(info, index++, "Kernel:", "Unknown");
        winkfetch_set_info(info, index++, "Arch:", "Unknown");
    }
    winkfetch_set_info(info, index++, "CPU:", cpu);
    winkfetch_set_info(info, index++, "Cores:", cores);
    winkfetch_get_gpu(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "GPU:", buffer);
    winkfetch_set_info(info, index++, "Mainboard:", board);
    winkfetch_get_memory(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "Memory:", buffer);
    winkfetch_get_swap(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "Swap:", buffer);
    winkfetch_get_disk(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "Root disk:", buffer);
    winkfetch_set_info(info, index++, "Storage:", storage);
    winkfetch_get_uptime(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "Uptime:", buffer);
    if (packages > 0) snprintf(buffer, sizeof(buffer), "%lu installed", packages);
    else snprintf(buffer, sizeof(buffer), "Not available");
    winkfetch_set_info(info, index++, "Packages:", buffer);
    winkfetch_set_info(info, index++, "Shell:", "WinkShell 1.0b");
    const char *desktop = getenv("XDG_CURRENT_DESKTOP");
    const char *session_type = getenv("XDG_SESSION_TYPE");
    if (desktop != NULL && desktop[0] != '\0' && session_type != NULL && session_type[0] != '\0') snprintf(session, sizeof(session), "%s (%s)", desktop, session_type);
    else if (desktop != NULL && desktop[0] != '\0') snprintf(session, sizeof(session), "%s", desktop);
    else if (session_type != NULL && session_type[0] != '\0') snprintf(session, sizeof(session), "%s", session_type);
    else snprintf(session, sizeof(session), "Console");
    winkfetch_set_info(info, index++, "Session:", session);
    winkfetch_set_info(info, index++, "Terminal:", terminal_path);
    const char *term = getenv("TERM");
    winkfetch_set_info(info, index++, "TERM:", term != NULL && term[0] != '\0' ? term : "Not set");
    winkfetch_get_local_ip(buffer, sizeof(buffer));
    winkfetch_set_info(info, index++, "Network:", buffer);
    const char *locale = getenv("LC_ALL");
    if (locale == NULL || locale[0] == '\0') locale = getenv("LANG");
    winkfetch_set_info(info, index++, "Locale:", locale != NULL && locale[0] != '\0' ? locale : "Unknown");
    winkfetch_set_info(info, index++, "Load avg:", load);
}
static void winkfetch_print_padding(size_t count)
{
    for (size_t i = 0; i < count; i++) {
        putchar(' ');
    }
}

static void winkfetch_print_colors(void)
{
    if (winkfetch_use_color) {
        printf(WINKFETCH_PURPLE "WLC symbol" WINKFETCH_COLOR_RESET " " WINKFETCH_PURPLE "purple" WINKFETCH_COLOR_RESET "   ");
        printf(WINKFETCH_GREEN "Username" WINKFETCH_COLOR_RESET " " WINKFETCH_GREEN "green" WINKFETCH_COLOR_RESET "   ");
        printf(WINKFETCH_WHITE "Root mark" WINKFETCH_COLOR_RESET " " WINKFETCH_WHITE "white" WINKFETCH_COLOR_RESET "   ");
        printf(WINKFETCH_GREY "Directory" WINKFETCH_COLOR_RESET " " WINKFETCH_GREY "grey" WINKFETCH_COLOR_RESET);
    } else {
        printf("WLC symbol purple   Username green   Root mark white   Directory grey");
    }
}

static void winkfetch_print_palette(void)
{
    static const int palette[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    if (winkfetch_use_color) {
        printf(WINKFETCH_PURPLE "Palette" WINKFETCH_COLOR_RESET "  ");
        for (size_t i = 0; i < sizeof(palette) / sizeof(palette[0]); i++) printf("\033[48;5;%dm  \033[0m", palette[i]);
    } else {
        printf("Palette  0 1 2 3 4 5 6 7 8 9 A B C D E F");
    }
}

static void winkfetch_print_output(const struct WinkfetchInfoLine *info, int show_logo)
{
    size_t rows = show_logo ? winkfetch_logo_count : 0;
    if (rows < WINKFETCH_INFO_COUNT + 4) rows = WINKFETCH_INFO_COUNT + 4;
    for (size_t row = 0; row < rows; row++) {
        const char *logo_line = show_logo && row < winkfetch_logo_count ? winkfetch_logo_lines[row] : "";
        if (show_logo) {
            if (logo_line[0] != '\0') {
                if (winkfetch_use_color) fputs(row >= 14 ? WINKFETCH_PURPLE : WINKFETCH_GREY, stdout);
                printf("%-*s", (int)winkfetch_logo_width, logo_line);
                if (winkfetch_use_color) fputs(WINKFETCH_COLOR_RESET, stdout);
            } else {
                winkfetch_print_padding(winkfetch_logo_width);
            }
            printf("  ");
        }
        if (row == 0) {
            if (winkfetch_use_color) printf(WINKFETCH_PURPLE "☆〜（ゝ。∂） WinkLinuxC" WINKFETCH_COLOR_RESET);
            else printf("☆〜（ゝ。∂） WinkLinuxC");
        } else if (row == 1) {
            if (winkfetch_use_color) printf(WINKFETCH_PURPLE "-----------------------" WINKFETCH_COLOR_RESET);
            else printf("-----------------------");
        } else if (row < WINKFETCH_INFO_COUNT + 2) {
            size_t item = row - 2;
            if (winkfetch_use_color) printf(WINKFETCH_PURPLE "%-12s" WINKFETCH_COLOR_RESET WINKFETCH_WHITE "%s" WINKFETCH_COLOR_RESET, info[item].label, info[item].value);
            else printf("%-12s%s", info[item].label, info[item].value);
        } else if (row == WINKFETCH_INFO_COUNT + 2) {
            if (winkfetch_use_color) printf(WINKFETCH_PURPLE "%-12s" WINKFETCH_COLOR_RESET, "Colors:");
            else printf("%-12s", "Colors:");
            winkfetch_print_colors();
        } else if (row == WINKFETCH_INFO_COUNT + 3) {
            winkfetch_print_palette();
        }
        putchar('\n');
    }
    if (winkfetch_use_color) fputs(WINKFETCH_COLOR_RESET, stdout);
}
static void winkfetch_print_help(const char *program)
{
    printf("Usage: %s [options]\n", program);
    printf("  --logo PATH   use a logo file instead of the built-in WinkLinuxC path\n");
    printf("  --logo none   print system information without a logo\n");
    printf("  --no-color    disable ANSI colors\n  --color       force ANSI colors\n");
    printf("  --help        show this help\n");
    printf("  --version     show the winkfetch version\n");
}

static int wink_fetch(int argc, char **argv)
{
    const char *logo_path = WINKFETCH_DEFAULT_LOGO_PATH;
    int show_logo = 1;
    int force_color = 0;
    winkfetch_use_color = isatty(STDOUT_FILENO) && getenv("NO_COLOR") == NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-color") == 0 || strcmp(argv[i], "-n") == 0) {
            winkfetch_use_color = 0;
            force_color = 0;
        } else if (strcmp(argv[i], "--color") == 0 || strcmp(argv[i], "-c") == 0) {
            winkfetch_use_color = 1;
            force_color = 1;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            winkfetch_print_help("winkfetch");
            return 0;
        } else if (strcmp(argv[i], "--version") == 0) {
            puts("winkfetch 1.0b");
            return 0;
        } else if (strcmp(argv[i], "--logo") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "winkfetch: --logo requires a path or 'none'\n");
                return 2;
            }
            logo_path = argv[++i];
            if (strcmp(logo_path, "none") == 0) {
                show_logo = 0;
            }
        } else {
            fprintf(stderr, "winkfetch: unknown option: %s\n", argv[i]);
            winkfetch_print_help("winkfetch");
            return 2;
        }
    }

    if (force_color) winkfetch_use_color = 1;
    if (show_logo && winkfetch_load_logo(logo_path) != 0) return 1;
    if (!show_logo) winkfetch_logo_width = 0;
    struct WinkfetchInfoLine info[WINKFETCH_INFO_COUNT];
    memset(info, 0, sizeof(info));
    winkfetch_collect_info(info);
    winkfetch_print_output(info, show_logo);
    return 0;
}


static int is_builtin(const char *s)
{
    static const char *names[] = {
        ":",".","[","about","bg","break","cd","clear","command","continue","cowsay","dirs","echo","eval","exec","exit","export","false","fg","fortune","help","history","jobs","kill","logout","matrix","passwd","printf","pwd","pushd","popd","read","return","set","shift","source","test","type","umask","uname","unset","wait","whoami","which","true","random","colors","hostname","env","winkfetch","winklogo","winkdoctor","winkfont","winktheme","winkcalc","winktime","winkgames","tictactoe","ttt","pong","winkversion","winkhelp","winkabout","winkhello","getopts","times","ulimit",NULL
    };
    for (int i = 0; names[i]; i++) if (!strcmp(s, names[i])) return 1;
    return 0;
}

static int builtin_run(int argc, char **argv)
{
    const char *cmd = argv[0];
    if (!strcmp(cmd, ":")) return 0;
    if (!strcmp(cmd, "true")) return 0;
    if (!strcmp(cmd, "false")) return 1;
    if (!strcmp(cmd, "exit") || !strcmp(cmd, "logout")) {
        int code = argc > 1 ? (int)strtol(argv[1], NULL, 10) : last_status;
        if (code < 0) code = 256 + code % 256;
        should_exit = 1;
        exit_status = code & 255;
        return exit_status;
    }
    if (!strcmp(cmd, "return")) return argc > 1 ? (int)strtol(argv[1], NULL, 10) : last_status;
    if (!strcmp(cmd, "break")) {
        if (!loop_depth) { fprintf(stderr, "winksh: break: not in a loop\n"); return 2; }
        loop_break = 1;
        return 0;
    }
    if (!strcmp(cmd, "continue")) {
        if (!loop_depth) { fprintf(stderr, "winksh: continue: not in a loop\n"); return 2; }
        loop_continue = 1;
        return 0;
    }
    if (!strcmp(cmd, "cd")) {
        const char *dest = argc > 1 ? argv[1] : getenv("HOME");
        if (!dest) dest = "/";
        if (!strcmp(dest, "-")) {
            dest = getenv("OLDPWD");
            if (!dest) { fprintf(stderr, "winksh: OLDPWD not set\n"); return 1; }
            puts(dest);
        }
        char old[PATH_MAX], now[PATH_MAX];
        if (!getcwd(old, sizeof(old))) old[0] = 0;
        if (chdir(dest) < 0) { fprintf(stderr, "winksh: cd: %s: %s\n", dest, strerror(errno)); return 1; }
        if (getcwd(now, sizeof(now))) {
            if (old[0]) setenv("OLDPWD", old, 1);
            setenv("PWD", now, 1);
        }
        return 0;
    }
    if (!strcmp(cmd, "pwd")) {
        char cwd[PATH_MAX];
        if (getcwd(cwd, sizeof(cwd))) { puts(cwd); return 0; }
        perror("pwd"); return 1;
    }
    if (!strcmp(cmd, "echo")) {
        int i = 1, newline = 1, escapes = 0;
        if (i < argc && !strcmp(argv[i], "-n")) { newline = 0; i++; }
        if (i < argc && !strcmp(argv[i], "-e")) { escapes = 1; i++; }
        else if (i < argc && !strcmp(argv[i], "-E")) i++;
        for (; i < argc; i++) {
            if (i > 1 && !(i == 2 && (!strcmp(argv[1], "-n") || !strcmp(argv[1], "-e") || !strcmp(argv[1], "-E")))) putchar(' ');
            const unsigned char *p = (const unsigned char *)argv[i];
            while (*p) {
                if (escapes && *p == '\\' && p[1]) {
                    p++;
                    if (*p == 'n') putchar('\n');
                    else if (*p == 't') putchar('\t');
                    else if (*p == 'r') putchar('\r');
                    else if (*p == 'b') putchar('\b');
                    else if (*p == 'a') putchar('\a');
                    else if (*p == 'v') putchar('\v');
                    else if (*p == 'f') putchar('\f');
                    else if (*p == 'c') return 0;
                    else putchar(*p);
                    p++;
                } else putchar(*p++);
            }
        }
        if (newline) putchar('\n');
        return 0;
    }
    if (!strcmp(cmd, "printf")) {
        if (argc < 2) return 0;
        const char *fmt = argv[1];
        int arg = 2;
        for (size_t i = 0; fmt[i]; i++) {
            if (fmt[i] == '\\' && fmt[i+1]) {
                i++;
                if (fmt[i] == 'n') putchar('\n');
                else if (fmt[i] == 't') putchar('\t');
                else if (fmt[i] == 'r') putchar('\r');
                else if (fmt[i] == 'b') putchar('\b');
                else if (fmt[i] == 'a') putchar('\a');
                else if (fmt[i] == 'v') putchar('\v');
                else if (fmt[i] == 'f') putchar('\f');
                else putchar(fmt[i]);
                continue;
            }
            if (fmt[i] != '%') { putchar(fmt[i]); continue; }
            if (fmt[i+1] == '%') { putchar('%'); i++; continue; }
            size_t start = i;
            i++;
            while (fmt[i] && strchr("-+ #0.123456789hlz", fmt[i])) i++;
            char spec = fmt[i];
            if (!spec) break;
            char form[64];
            size_t fp = 0;
            form[fp++] = '%';
            for (size_t k = start + 1; k < i && fp + 2 < sizeof(form); k++) {
                if (fmt[k] != 'h' && fmt[k] != 'l' && fmt[k] != 'z' && fmt[k] != 'j' && fmt[k] != 't' && fmt[k] != 'L') form[fp++] = fmt[k];
            }
            form[fp++] = spec;
            form[fp] = 0;
            const char *v = arg < argc ? argv[arg++] : "";
            if (spec == 's') printf(form, v);
            else if (spec == 'c') printf(form, (int)(v[0] ? v[0] : 0));
            else if (strchr("di", spec)) printf(form, (int)strtol(v, NULL, 0));
            else if (strchr("uoxX", spec)) printf(form, (unsigned int)strtoul(v, NULL, 0));
            else if (strchr("fFeEgG", spec)) printf(form, strtod(v, NULL));
            else if (spec == 'b') {
                for (size_t k = 0; v[k]; k++) {
                    if (v[k] == '\\' && v[k+1]) {
                        k++;
                        if (v[k] == 'n') putchar('\n');
                        else if (v[k] == 't') putchar('\t');
                        else if (v[k] == 'c') return 0;
                        else putchar(v[k]);
                    } else putchar(v[k]);
                }
            } else { putchar('%'); putchar(spec); }
        }
        return ferror(stdout) ? 1 : 0;
    }
    if (!strcmp(cmd, "export")) {
        if (argc == 1) {
            extern char **environ;
            for (char **e = environ; *e; e++) printf("export %s\n", *e);
            return 0;
        }
        for (int i = 1; i < argc; i++) {
            char *eq = strchr(argv[i], '=');
            if (eq) {
                char *name = strndup(argv[i], (size_t)(eq - argv[i]));
                if (!valid_identifier(name)) { fprintf(stderr, "winksh: export: invalid name: %s\n", name); free(name); return 1; }
                setenv(name, eq+1, 1);
                free(name);
            } else {
                if (!valid_identifier(argv[i])) { fprintf(stderr, "winksh: export: invalid name: %s\n", argv[i]); return 1; }
                const char *v = getenv(argv[i]);
                if (!v) setenv(argv[i], "", 1);
            }
        }
        return 0;
    }
    if (!strcmp(cmd, "unset")) {
        for (int i = 1; i < argc; i++) unsetenv(argv[i]);
        return 0;
    }
    if (!strcmp(cmd, "env")) {
        extern char **environ;
        for (char **e = environ; *e; e++) puts(*e);
        return 0;
    }
    if (!strcmp(cmd, "set")) {
        if (argc > 1 && !strcmp(argv[1], "--")) {
            for (int i = 0; i < positional_count; i++) free(positional[i]);
            free(positional);
            positional_count = argc - 2;
            positional = calloc((size_t)positional_count + 1, sizeof(char *));
            if (!positional) return 125;
            for (int i = 0; i < positional_count; i++) positional[i] = xstrdup(argv[i+2]);
            return 0;
        }
        extern char **environ;
        for (char **e = environ; *e; e++) puts(*e);
        return 0;
    }
    if (!strcmp(cmd, "shift")) {
        int amount = argc > 1 ? (int)strtol(argv[1], NULL, 10) : 1;
        if (amount < 0 || amount > positional_count) { fprintf(stderr, "winksh: shift: invalid count\n"); return 1; }
        for (int i = 0; i < amount; i++) free(positional[i]);
        memmove(positional, positional + amount, (size_t)(positional_count - amount) * sizeof(char *));
        positional_count -= amount;
        return 0;
    }
    if (!strcmp(cmd, "history")) {
        if (argc > 1 && !strcmp(argv[1], "-c")) {
            for (size_t i = 0; i < history_count; i++) free(history[i]);
            history_count = history_pos = 0;
            if (history_path[0]) unlink(history_path);
            return 0;
        }
        for (size_t i = 0; i < history_count; i++) printf("%5zu  %s\n", i+1, history[i]);
        return 0;
    }
    if (!strcmp(cmd, "winkfetch")) return wink_fetch(argc, argv);
    if (!strcmp(cmd, "winklogo")) { wink_print_logo(); return 0; }
    if (!strcmp(cmd, "winkdoctor")) return wink_doctor();
    if (!strcmp(cmd, "winkfont")) return wink_font(argc, argv);
    if (!strcmp(cmd, "winktheme")) return wink_theme();
    if (!strcmp(cmd, "winkcalc")) return wink_calc(argc, argv);
    if (!strcmp(cmd, "winktime")) return wink_time();
    if (!strcmp(cmd, "tictactoe") || !strcmp(cmd, "ttt")) return wink_tictactoe();
    if (!strcmp(cmd, "pong")) return wink_pong();
    if (!strcmp(cmd, "winkgames")) {
        puts("WinkLinuxC terminal games\n");
        puts("  tictactoe    Play tic-tac-toe against the machine");
        puts("  pong         Play paddle pong with the arrow keys or A/D");
        puts("\nUse q to leave either game.");
        return 0;
    }
    if (!strcmp(cmd, "winkversion")) { printf("WinkShell %s\nWinkLinuxC shell environment\n", VERSION); return 0; }
    if (!strcmp(cmd, "winkabout") || !strcmp(cmd, "winkhelp")) {
        wink_print_logo();
        printf("\nWinkShell %s\n", VERSION);
        puts("A command shell made for WinkLinuxC.");
        puts("\nSystem commands:");
        puts("  winkfetch (built-in)  winklogo winkdoctor winkfont winktheme winktime winkcalc");
        puts("  winkgames tictactoe pong fortune cowsay matrix random colors");
        puts("  winkfont status | list | apply FONT");
        puts("\nShell commands:");
        puts("  cd pwd ls cat cp mv rm mkdir rmdir touch ln find grep sed awk");
        puts("  echo printf export unset env set read getopts history which type jobs fg bg");
        puts("  ulimit umask times kill wait passwd command source eval exec");
        puts("\nSyntax:");
        puts("  ;  &&  ||  |  &  <  >  >>  2>  2>>  2>&1  &>  <<<");
        puts("  if/then/else/fi  for/in/do/done  while  until  case/in/esac");
        puts("\nExternal commands depend on the utilities installed in WinkLinuxC.");
        return 0;
    }
    if (!strcmp(cmd, "winkhello")) {
        printf("Hello, %s. Welcome to WinkLinuxC.\n", getenv("USER") ? getenv("USER") : "root");
        return 0;
    }
    if (!strcmp(cmd, "clear")) { fputs("\033[H\033[2J", stdout); return 0; }
    if (!strcmp(cmd, "colors")) {
        for (int i = 0; i < 16; i++) printf("\033[48;5;%dm %3d \033[0m%s", i, i, i % 4 == 3 ? "\n" : "");
        for (int i = 16; i < 232; i++) printf("\033[48;5;%dm %3d \033[0m%s", i, i, (i - 16) % 12 == 11 ? "\n" : "");
        for (int i = 232; i < 256; i++) printf("\033[48;5;%dm %3d \033[0m%s", i, i, i % 6 == 3 ? "\n" : "");
        return 0;
    }
    if (!strcmp(cmd, "about")) {
        puts("WinkShell " VERSION " - the WinkLinuxC command shell");
        puts("A custom interactive shell built for WinkLinuxC.");
        puts("Includes scripting, process control, system tools and terminal games.");
        return 0;
    }
    if (!strcmp(cmd, "help")) {
        puts("WinkShell " VERSION "");
        puts("Commands: cd pwd echo printf export unset env set read getopts history type which");
        puts("          ulimit umask times jobs fg bg kill wait source eval exec");
        puts("WinkLinuxC: winkfetch (built-in) winklogo winkdoctor winkfont winktheme winkcalc winktime");
        puts("            winkgames tictactoe ttt pong winkversion winkhelp winkhello");
        puts("          test [ true false exit source . eval exec umask kill jobs fg bg wait");
        puts("          clear colors about fortune cowsay matrix random dirs pushd popd uname");
        puts("Syntax:   ;  &&  ||  |  &  <  >  >>  2>  2>>  2>&1  &>  &>>  <<<");
        puts("Scripts:   if/then/else/fi, for/in/do/done, while, until, case/in/esac, break, continue");
        puts("Expansion: $NAME ${NAME} $? $$ $! $0-$9 $(command) $((math)) `command` ~ wildcards");
        puts("Use 'help name' for a quick command description.");
        if (argc > 1) printf("%s is handled by WinkShell or searched through PATH.\n", argv[1]);
        return 0;
    }
    if (!strcmp(cmd, "which") || !strcmp(cmd, "type")) {
        int status = 0;
        for (int i = 1; i < argc; i++) {
            if (is_builtin(argv[i])) printf("%s is a shell builtin\n", argv[i]);
            else {
                char path[PATH_MAX];
                if (path_search(argv[i], path, sizeof(path))) puts(path);
                else { fprintf(stderr, "%s: not found\n", argv[i]); status = 1; }
            }
        }
        return status;
    }
    if (!strcmp(cmd, "whoami")) { puts(getenv("USER") ? getenv("USER") : "root"); return 0; }
    if (!strcmp(cmd, "hostname")) {
        char h[256];
        if (gethostname(h, sizeof(h)-1) < 0) { perror("hostname"); return 1; }
        puts(h); return 0;
    }
    if (!strcmp(cmd, "uname")) {
        struct utsname u;
        if (uname(&u) < 0) { perror("uname"); return 1; }
        int all = argc == 1;
        int printed = 0;
        for (int i = 1; i < argc; i++) {
            const char *s = argv[i];
            if (!strcmp(s, "-a")) all = 1;
        }
        if (all) printf("%s %s %s %s %s\n", u.sysname, u.nodename, u.release, u.version, u.machine);
        else {
            for (int i = 1; i < argc; i++) {
                const char *s = argv[i];
                const char *v = NULL;
                if (!strcmp(s, "-s")) v = u.sysname;
                else if (!strcmp(s, "-n")) v = u.nodename;
                else if (!strcmp(s, "-r")) v = u.release;
                else if (!strcmp(s, "-v")) v = u.version;
                else if (!strcmp(s, "-m")) v = u.machine;
                if (v) { if (printed++) putchar(' '); fputs(v, stdout); }
            }
            putchar('\n');
        }
        return 0;
    }
    if (!strcmp(cmd, "umask")) {
        mode_t mask = umask(0);
        umask(mask);
        if (argc == 1) { printf("%04o\n", mask); return 0; }
        char *end;
        long value = strtol(argv[1], &end, 8);
        if (*end || value < 0 || value > 0777) { fprintf(stderr, "winksh: umask: invalid mode\n"); return 1; }
        umask((mode_t)value);
        return 0;
    }
    if (!strcmp(cmd, "passwd")) {
        char current[1024], next[1024], confirm[1024];
        if (read_secret("Current password: ", current, sizeof(current)) < 0) return 1;
        int valid = verify_password(password_path(), current);
        memset(current, 0, sizeof(current));
        if (valid != 1) { puts("Authentication failure."); return 1; }
        if (read_secret("New password: ", next, sizeof(next)) < 0) return 1;
        if (!next[0]) { puts("Password cannot be empty."); memset(next, 0, sizeof(next)); return 1; }
        if (read_secret("Retype new password: ", confirm, sizeof(confirm)) < 0) { memset(next, 0, sizeof(next)); return 1; }
        if (strcmp(next, confirm)) {
            puts("Passwords do not match.");
            memset(next, 0, sizeof(next));
            memset(confirm, 0, sizeof(confirm));
            return 1;
        }
        int saved = save_password(password_path(), next);
        memset(next, 0, sizeof(next));
        memset(confirm, 0, sizeof(confirm));
        if (saved < 0) { fprintf(stderr, "winksh: passwd: %s\n", strerror(errno)); return 1; }
        puts("Password updated.");
        return 0;
    }
    if (!strcmp(cmd, "read")) {
        char *line = NULL;
        size_t cap = 0;
        if (getline(&line, &cap, stdin) < 0) { free(line); return 1; }
        trim_newline(line);
        const char *name = argc > 1 ? argv[1] : "REPLY";
        if (!valid_identifier(name)) { free(line); return 2; }
        setenv(name, line, 1);
        free(line);
        return 0;
    }
    if (!strcmp(cmd, "eval")) {
        if (argc < 2) return 0;
        size_t n = 1;
        for (int i = 1; i < argc; i++) n += strlen(argv[i]) + 1;
        char *line = calloc(1, n);
        if (!line) return 125;
        for (int i = 1; i < argc; i++) { if (i > 1) strcat(line, " "); strcat(line, argv[i]); }
        int result = execute_text(line);
        free(line);
        return result;
    }
    if (!strcmp(cmd, "source") || !strcmp(cmd, ".")) {
        if (argc < 2) { fprintf(stderr, "winksh: %s: filename required\n", cmd); return 2; }
        return run_script(argv[1]);
    }
    if (!strcmp(cmd, "test") || !strcmp(cmd, "[")) {
        if (!strcmp(cmd, "[") && argc > 1 && !strcmp(argv[argc-1], "]")) argc--;
        return builtin_test(argc, argv);
    }
    if (!strcmp(cmd, "fortune")) {
        static const char *quotes[] = {
            "There is no place like /.",
            "It works on my machine. Now make it work on yours.",
            "A good shell makes the command line feel like home.",
            "The best bug is the one you never introduce.",
            "Keep calm and read the man page.",
            "rm -rf / is not a personality trait.",
            "One more command. Then one more.",
            "The terminal is quiet because it is waiting for you.",
            "A prompt is just a question with a cursor.",
            "Make it work. Make it clear. Make it yours.",
            "There is always another way to pipe it.",
            "Small tools, sharp edges, careful hands.",
            "If it is worth automating, it is worth understanding.",
            "The shell remembers what you teach it.",
            "No shortcut beats knowing what the command does.",
            "Today is a good day to fix one annoying thing.",
            "The best interface is the one that gets out of your way.",
            "A clean exit status is a beautiful thing.",
            "Keep your backups close and your wildcards closer."
        };
        unsigned char r = 0;
        secure_random(&r, 1);
        puts(quotes[r % (sizeof(quotes)/sizeof(quotes[0]))]);
        return 0;
    }
    if (!strcmp(cmd, "random")) {
        unsigned int r;
        if (secure_random((unsigned char *)&r, sizeof(r)) < 0) r = (unsigned int)rand();
        if (argc >= 3) {
            long lo = strtol(argv[1], NULL, 10), hi = strtol(argv[2], NULL, 10);
            if (hi < lo) { long t = lo; lo = hi; hi = t; }
            unsigned long range = (unsigned long)hi - (unsigned long)lo;
            if (range < UINT_MAX) printf("%ld\n", lo + (long)(r % (range + 1)));
            else printf("%u\n", r);
        } else printf("%u\n", r);
        return 0;
    }
    if (!strcmp(cmd, "cowsay")) {
        size_t n = 0;
        for (int i = 1; i < argc; i++) n += strlen(argv[i]) + 1;
        char *msg = calloc(1, n + 1);
        if (!msg) return 125;
        for (int i = 1; i < argc; i++) { if (i > 1) strcat(msg, " "); strcat(msg, argv[i]); }
        if (!*msg) strcpy(msg, "Moo.");
        size_t len = strlen(msg);
        putchar(' '); for (size_t i = 0; i < len + 2; i++) putchar('_');
        printf("\n< %s >\n ", msg);
        for (size_t i = 0; i < len + 2; i++) putchar('-');
        puts("\n        \\   ^__^\n         \\  (oo)\\_______\n            (__)\\       )\\/\\\n                ||----w |\n                ||     ||");
        free(msg);
        return 0;
    }
    if (!strcmp(cmd, "matrix")) {
        unsigned char r = 1;
        for (int row = 0; row < 12; row++) {
            for (int col = 0; col < 64; col++) {
                secure_random(&r, 1);
                printf("\033[1;32m%c", (char)('0' + r % 10));
            }
            puts("\033[0m");
        }
        return 0;
    }
    if (!strcmp(cmd, "dirs")) { char cwd[PATH_MAX]; puts(getcwd(cwd, sizeof(cwd)) ? cwd : "/"); return 0; }
    if (!strcmp(cmd, "pushd")) {
        char cwd[PATH_MAX];
        if (!getcwd(cwd, sizeof(cwd))) return 1;
        if (directory_depth >= 64) { fprintf(stderr, "winksh: pushd: directory stack full\n"); return 1; }
        if (argc > 1 && chdir(argv[1]) < 0) { perror("pushd"); return 1; }
        directory_stack[directory_depth++] = xstrdup(cwd);
        if (getcwd(cwd, sizeof(cwd))) puts(cwd);
        return 0;
    }
    if (!strcmp(cmd, "popd")) {
        if (!directory_depth) { fprintf(stderr, "winksh: popd: directory stack empty\n"); return 1; }
        if (chdir(directory_stack[directory_depth-1]) < 0) { perror("popd"); return 1; }
        free(directory_stack[--directory_depth]);
        char cwd[PATH_MAX]; puts(getcwd(cwd, sizeof(cwd)) ? cwd : "/");
        return 0;
    }
    if (!strcmp(cmd, "jobs")) return builtin_jobs(argc, argv);
    if (!strcmp(cmd, "fg")) return builtin_job_control(argc, argv, 1);
    if (!strcmp(cmd, "bg")) return builtin_job_control(argc, argv, 0);
    if (!strcmp(cmd, "wait")) return builtin_wait(argc, argv);
    if (!strcmp(cmd, "kill")) return builtin_kill(argc, argv);
    if (!strcmp(cmd, "getopts")) return builtin_getopts(argc, argv);
    if (!strcmp(cmd, "times")) return builtin_times();
    if (!strcmp(cmd, "ulimit")) return builtin_ulimit(argc, argv);
    return -1;
}

static void job_remove(int index)
{
    if (index < 0 || index >= job_count) return;
    free(jobs[index].command);
    memmove(jobs + index, jobs + index + 1, (size_t)(job_count - index - 1) * sizeof(jobs[0]));
    job_count--;
}

static int job_add(pid_t pgid, const char *command, int running)
{
    if (job_count >= MAX_JOBS) {
        fprintf(stderr, "winksh: job table full\n");
        return -1;
    }
    Job *j = &jobs[job_count++];
    j->id = next_job_id++;
    j->pgid = pgid;
    j->command = xstrdup(command ? command : "background job");
    j->running = running;
    return j->id;
}

static int job_find(const char *s)
{
    if (!s || !*s) return job_count ? job_count - 1 : -1;
    if (*s == '%') s++;
    char *end;
    long id = strtol(s, &end, 10);
    if (*end) return -1;
    for (int i = 0; i < job_count; i++) if (jobs[i].id == id) return i;
    return -1;
}

static void reap_jobs(void)
{
    for (int i = 0; i < job_count;) {
        int removed = 0;
        for (;;) {
            int status;
            pid_t r = waitpid(-jobs[i].pgid, &status, WNOHANG | WUNTRACED);
            if (r == 0) break;
            if (r < 0) {
                if (errno == ECHILD) removed = 1;
                break;
            }
            if (WIFSTOPPED(status)) {
                jobs[i].running = 0;
                break;
            }
            if (WIFEXITED(status) || WIFSIGNALED(status)) continue;
        }
        if (removed) {
            printf("[%d] Done                 %s\n", jobs[i].id, jobs[i].command);
            job_remove(i);
        } else i++;
    }
}

static int wait_job_index(int index, int foreground)
{
    if (index < 0 || index >= job_count) return 1;
    pid_t pgid = jobs[index].pgid;
    if (foreground && interactive_shell) tcsetpgrp(shell_terminal, pgid);
    if (foreground) kill(-pgid, SIGCONT);
    int result = 0;
    for (;;) {
        int status = 0;
        pid_t r = waitpid(-pgid, &status, WUNTRACED);
        if (r < 0) {
            if (errno == EINTR && !interrupted) continue;
            if (errno == ECHILD) {
                if (foreground && interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
                job_remove(index);
                return result;
            }
            if (foreground && interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
            return 1;
        }
        if (WIFSTOPPED(status)) {
            jobs[index].running = 0;
            if (foreground && interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
            fprintf(stderr, "[%d] Stopped                 %s\n", jobs[index].id, jobs[index].command);
            return 128 + WSTOPSIG(status);
        }
        if (WIFEXITED(status)) result = WEXITSTATUS(status);
        else if (WIFSIGNALED(status)) result = 128 + WTERMSIG(status);
    }
}

static int builtin_jobs(int argc, char **argv)
{
    (void)argc;
    (void)argv;
    reap_jobs();
    for (int i = 0; i < job_count; i++)
        printf("[%d] %s\t%ld\t%s\n", jobs[i].id, jobs[i].running ? "Running" : "Stopped", (long)jobs[i].pgid, jobs[i].command);
    return 0;
}

static int builtin_kill(int argc, char **argv)
{
    int sig = SIGTERM, start = 1;
    if (argc < 2) { fprintf(stderr, "winksh: kill: usage: kill [-SIGNAL] pid...\n"); return 2; }
    if (argv[1][0] == '-') {
        const char *s = argv[1] + 1;
        if (!strcmp(s, "0")) sig = 0;
        else if (!strcasecmp(s, "HUP")) sig = SIGHUP;
        else if (!strcasecmp(s, "INT")) sig = SIGINT;
        else if (!strcasecmp(s, "QUIT")) sig = SIGQUIT;
        else if (!strcasecmp(s, "KILL")) sig = SIGKILL;
        else if (!strcasecmp(s, "TERM")) sig = SIGTERM;
        else if (!strcasecmp(s, "STOP")) sig = SIGSTOP;
        else if (!strcasecmp(s, "TSTP")) sig = SIGTSTP;
        else if (!strcasecmp(s, "CONT")) sig = SIGCONT;
        else { char *end; long v = strtol(s, &end, 10); if (*end || v < 0 || v >= NSIG) { fprintf(stderr, "winksh: kill: invalid signal\n"); return 2; } sig = (int)v; }
        start++;
    }
    int status = 0;
    for (int i = start; i < argc; i++) {
        char *end;
        long pid = strtol(argv[i], &end, 10);
        if (*end || pid == 0) { fprintf(stderr, "winksh: kill: invalid pid: %s\n", argv[i]); status = 1; continue; }
        if (kill((pid_t)pid, sig) < 0) { fprintf(stderr, "winksh: kill: %s: %s\n", argv[i], strerror(errno)); status = 1; }
    }
    return status;
}

static int builtin_wait(int argc, char **argv)
{
    if (argc > 1) {
        int i = job_find(argv[1]);
        if (i < 0) { fprintf(stderr, "winksh: wait: no such job\n"); return 127; }
        return wait_job_index(i, 0);
    }
    int result = 0;
    while (job_count) result = wait_job_index(job_count - 1, 0);
    return result;
}

static int builtin_job_control(int argc, char **argv, int foreground)
{
    if (argc < 2 && job_count == 0) { fprintf(stderr, "winksh: %s: no current job\n", foreground ? "fg" : "bg"); return 1; }
    int i = job_find(argc > 1 ? argv[1] : NULL);
    if (i < 0) { fprintf(stderr, "winksh: %s: no such job\n", foreground ? "fg" : "bg"); return 1; }
    if (!foreground) {
        if (kill(-jobs[i].pgid, SIGCONT) < 0) { perror("bg"); return 1; }
        jobs[i].running = 1;
        printf("[%d] %s &\n", jobs[i].id, jobs[i].command);
        return 0;
    }
    printf("%s\n", jobs[i].command);
    return wait_job_index(i, 1);
}

static int apply_redirections(Redir *r)
{
    for (; r; r = r->next) {
        if (r->type == RD_ERR_DUP) {
            if (dup2(STDOUT_FILENO, STDERR_FILENO) < 0) { perror("2>&1"); return -1; }
            continue;
        }
        StringVec fields = {0};
        expand_word(r->target, &fields);
        if (fields.n != 1) {
            fprintf(stderr, "winksh: redirection: expected one filename\n");
            vec_free(&fields);
            return -1;
        }
        int fd = -1, target = STDIN_FILENO;
        const char *path = fields.v[0];
        if (r->type == RD_HERESTR) {
            FILE *tmp = tmpfile();
            if (!tmp) { perror("winksh: here-string"); vec_free(&fields); return -1; }
            fputs(path, tmp);
            fputc('\n', tmp);
            fflush(tmp);
            rewind(tmp);
            fd = dup(fileno(tmp));
            fclose(tmp);
            target = STDIN_FILENO;
        } else {
            int flags = O_CLOEXEC;
            mode_t mode = 0666;
            switch (r->type) {
                case RD_IN: flags |= O_RDONLY; target = STDIN_FILENO; break;
                case RD_OUT: flags |= O_WRONLY | O_CREAT | O_TRUNC; target = STDOUT_FILENO; break;
                case RD_APPEND: flags |= O_WRONLY | O_CREAT | O_APPEND; target = STDOUT_FILENO; break;
                case RD_ERR_OUT: flags |= O_WRONLY | O_CREAT | O_TRUNC; target = STDERR_FILENO; break;
                case RD_ERR_APPEND: flags |= O_WRONLY | O_CREAT | O_APPEND; target = STDERR_FILENO; break;
                case RD_BOTH_OUT: flags |= O_WRONLY | O_CREAT | O_TRUNC; target = -1; break;
                case RD_BOTH_APPEND: flags |= O_WRONLY | O_CREAT | O_APPEND; target = -1; break;
                default: break;
            }
            fd = open(path, flags, mode);
        }
        if (fd < 0) {
            fprintf(stderr, "winksh: %s: %s\n", path, strerror(errno));
            vec_free(&fields);
            return -1;
        }
        if (target == -1) {
            if (dup2(fd, STDOUT_FILENO) < 0 || dup2(fd, STDERR_FILENO) < 0) { perror("winksh: redirection"); close(fd); vec_free(&fields); return -1; }
        } else if (dup2(fd, target) < 0) {
            perror("winksh: redirection"); close(fd); vec_free(&fields); return -1;
        }
        close(fd);
        vec_free(&fields);
    }
    return 0;
}

typedef struct {
    int fd[3];
    int valid;
} SavedFds;

static int save_standard_fds(SavedFds *s)
{
    s->valid = 0;
    for (int i = 0; i < 3; i++) {
        s->fd[i] = dup(i);
        if (s->fd[i] < 0) {
            for (int j = 0; j < i; j++) close(s->fd[j]);
            return -1;
        }
    }
    s->valid = 1;
    return 0;
}

static void restore_standard_fds(SavedFds *s)
{
    if (!s->valid) return;
    fflush(NULL);
    for (int i = 0; i < 3; i++) { dup2(s->fd[i], i); close(s->fd[i]); }
    s->valid = 0;
}

static int run_ast(Ast *a, int child_context);

static int run_simple(Ast *a, int child_context)
{
    EnvBackup *backup = NULL;
    size_t first_command = 0;
    for (; first_command < a->word_count; first_command++) {
        char *eq = strchr(a->words[first_command], '=');
        if (!eq) break;
        char *name = strndup(a->words[first_command], (size_t)(eq - a->words[first_command]));
        if (!valid_identifier(name)) { free(name); break; }
        StringVec vals = {0};
        expand_word(eq + 1, &vals);
        size_t total = 1;
        for (size_t j = 0; j < vals.n; j++) total += strlen(vals.v[j]) + (j != 0);
        char *value = calloc(1, total);
        if (!value) { perror("winksh"); exit(125); }
        for (size_t j = 0; j < vals.n; j++) { if (j) strcat(value, " "); strcat(value, vals.v[j]); }
        env_backup_set(&backup, name, value);
        free(value);
        free(name);
        vec_free(&vals);
    }
    if (first_command == a->word_count) {
        env_backup_discard(backup);
        if (child_context) return apply_redirections(a->redirs) < 0 ? 1 : 0;
        SavedFds saved;
        if (save_standard_fds(&saved) < 0) return 1;
        int result = apply_redirections(a->redirs) < 0 ? 1 : 0;
        restore_standard_fds(&saved);
        return result;
    }
    int argc = 0;
    char **argv = expand_words(a->words + first_command, a->word_count - first_command, &argc);
    if (!argc) { free_argv(argv, argc); env_backup_restore(backup); return 0; }
    int force_external = 0;
    if (!strcmp(argv[0], "command")) {
        if (argc >= 3 && !strcmp(argv[1], "-v")) {
            char path[PATH_MAX];
            int found = is_builtin(argv[2]) || path_search(argv[2], path, sizeof(path));
            if (found) puts(is_builtin(argv[2]) ? argv[2] : path);
            free_argv(argv, argc);
            env_backup_restore(backup);
            return found ? 0 : 1;
        }
        if (argc >= 2) {
            free(argv[0]);
            memmove(argv, argv + 1, (size_t)argc * sizeof(char *));
            argc--;
            force_external = 1;
        } else { free_argv(argv, argc); env_backup_restore(backup); return 0; }
    }
    if (!strcmp(argv[0], "exec")) {
        if (argc == 1) { free_argv(argv, argc); env_backup_restore(backup); return 0; }
        free(argv[0]);
        memmove(argv, argv + 1, (size_t)argc * sizeof(char *));
        argc--;
        force_external = 1;
        child_context = 1;
    }
    int builtin = !force_external && is_builtin(argv[0]);
    if (child_context) {
        if (apply_redirections(a->redirs) < 0) { free_argv(argv, argc); env_backup_restore(backup); return 1; }
        int result;
        if (builtin) result = builtin_run(argc, argv);
        else {
            execvp(argv[0], argv);
            fprintf(stderr, "winksh: %s: %s\n", argv[0], errno == ENOENT ? "command not found" : strerror(errno));
            result = errno == ENOENT ? 127 : 126;
        }
        free_argv(argv, argc);
        env_backup_restore(backup);
        return result;
    }
    if (builtin) {
        SavedFds saved;
        if (save_standard_fds(&saved) < 0) { perror("winksh: dup"); free_argv(argv, argc); env_backup_restore(backup); return 1; }
        int result = apply_redirections(a->redirs) < 0 ? 1 : builtin_run(argc, argv);
        fflush(NULL);
        restore_standard_fds(&saved);
        free_argv(argv, argc);
        env_backup_restore(backup);
        return result;
    }
    pid_t pid = fork();
    if (pid < 0) {
        fprintf(stderr, "winksh: fork: %s\n", strerror(errno));
        free_argv(argv, argc); env_backup_restore(backup); return 1;
    }
    if (pid == 0) {
        setpgid(0, 0);
        signal(SIGINT, SIG_DFL); signal(SIGQUIT, SIG_DFL); signal(SIGTSTP, SIG_DFL); signal(SIGTTIN, SIG_DFL); signal(SIGTTOU, SIG_DFL);
        if (apply_redirections(a->redirs) < 0) _exit(1);
        execvp(argv[0], argv);
        fprintf(stderr, "winksh: %s: %s\n", argv[0], errno == ENOENT ? "command not found" : strerror(errno));
        _exit(errno == ENOENT ? 127 : 126);
    }
    setpgid(pid, pid);
    if (interactive_shell) tcsetpgrp(shell_terminal, pid);
    int status = 0;
    pid_t w;
    do { w = waitpid(pid, &status, WUNTRACED); } while (w < 0 && errno == EINTR && !interrupted);
    if (interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
    int result = 1;
    if (w == pid) {
        if (WIFSTOPPED(status)) {
            int id = job_add(pid, argv[0], 0);
            fprintf(stderr, "[%d] Stopped %s\n", id, argv[0]);
            result = 128 + WSTOPSIG(status);
        } else result = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + (WIFSIGNALED(status) ? WTERMSIG(status) : 0);
    }
    free_argv(argv, argc);
    env_backup_restore(backup);
    return result;
}

static void pipeline_collect(Ast *a, Ast ***items, size_t *count, size_t *cap)
{
    if (a->type == AST_PIPE) {
        pipeline_collect(a->left, items, count, cap);
        pipeline_collect(a->right, items, count, cap);
        return;
    }
    if (*count == *cap) {
        *cap = *cap ? *cap * 2 : 8;
        *items = xrealloc(*items, *cap * sizeof((*items)[0]));
    }
    (*items)[(*count)++] = a;
}

static int run_pipeline(Ast *a, int child_context)
{
    Ast **items = NULL;
    size_t count = 0, cap = 0;
    pipeline_collect(a, &items, &count, &cap);
    if (count < 2) { free(items); return run_simple(a, child_context); }
    int (*pipes)[2] = calloc(count - 1, sizeof(int[2]));
    pid_t *pids = calloc(count, sizeof(pid_t));
    if (!pipes || !pids) { perror("winksh"); free(pipes); free(pids); free(items); return 125; }
    for (size_t i = 0; i + 1 < count; i++) {
        if (pipe(pipes[i]) < 0) {
            perror("winksh: pipe");
            for (size_t j = 0; j < i; j++) { close(pipes[j][0]); close(pipes[j][1]); }
            free(pipes); free(pids); free(items); return 1;
        }
    }
    pid_t pgid = 0;
    size_t launched = 0;
    for (size_t i = 0; i < count; i++) {
        pid_t pid = fork();
        if (pid < 0) { fprintf(stderr, "winksh: fork: %s\n", strerror(errno)); break; }
        if (pid == 0) {
            if (!child_context) {
                if (pgid) setpgid(0, pgid);
                else setpgid(0, 0);
                signal(SIGINT, SIG_DFL); signal(SIGQUIT, SIG_DFL); signal(SIGTSTP, SIG_DFL); signal(SIGTTIN, SIG_DFL); signal(SIGTTOU, SIG_DFL);
            }
            if (i > 0) dup2(pipes[i-1][0], STDIN_FILENO);
            if (i + 1 < count) dup2(pipes[i][1], STDOUT_FILENO);
            for (size_t j = 0; j + 1 < count; j++) { close(pipes[j][0]); close(pipes[j][1]); }
            int status = run_ast(items[i], 1);
            fflush(NULL);
            _exit(status & 255);
        }
        pids[i] = pid;
        if (!pgid) pgid = pid;
        if (!child_context) setpgid(pid, pgid);
        launched++;
    }
    for (size_t i = 0; i + 1 < count; i++) { close(pipes[i][0]); close(pipes[i][1]); }
    free(pipes);
    if (!child_context && interactive_shell && pgid) tcsetpgrp(shell_terminal, pgid);
    int result = launched == count ? 0 : 1;
    size_t finished = 0;
    while (finished < launched) {
        int status = 0;
        pid_t w = child_context ? waitpid(-1, &status, 0) : waitpid(-pgid, &status, WUNTRACED);
        if (w < 0) {
            if (errno == EINTR && !interrupted) continue;
            if (errno == ECHILD) break;
            result = 1;
            break;
        }
        if (WIFSTOPPED(status)) {
            if (!child_context) {
                int id = job_add(pgid, "pipeline", 0);
                fprintf(stderr, "[%d] Stopped pipeline\n", id);
                result = 128 + WSTOPSIG(status);
            }
            break;
        }
        finished++;
        if (w == pids[count-1])
            result = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + (WIFSIGNALED(status) ? WTERMSIG(status) : 0);
    }
    if (!child_context && interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
    free(items); free(pids);
    return result;
}

static int run_ast(Ast *a, int child_context)
{
    if (!a) return last_status;
    int result = 0;
    switch (a->type) {
        case AST_SIMPLE:
            result = run_simple(a, child_context);
            last_status = result;
            return result;
        case AST_PIPE:
            result = run_pipeline(a, child_context);
            last_status = result;
            return result;
        case AST_LIST:
            result = run_ast(a->left, child_context);
            last_status = result;
            if (!child_context && should_exit) return result;
            result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_AND:
            result = run_ast(a->left, child_context);
            last_status = result;
            if (result == 0) result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_OR:
            result = run_ast(a->left, child_context);
            last_status = result;
            if (result != 0) result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_IF:
            result = run_ast(a->left, child_context);
            last_status = result;
            if (result == 0) result = run_ast(a->right, child_context);
            else if (a->third) result = run_ast(a->third, child_context);
            last_status = result;
            return result;
        case AST_WHILE:
        case AST_UNTIL: {
            int until = a->type == AST_UNTIL;
            int body_ran = 0;
            loop_depth++;
            for (;;) {
                int condition = run_ast(a->left, child_context);
                last_status = condition;
                if ((!until && condition != 0) || (until && condition == 0)) {
                    if (!body_ran) result = condition;
                    break;
                }
                body_ran = 1;
                loop_break = 0;
                loop_continue = 0;
                result = run_ast(a->right, child_context);
                if (loop_break) { loop_break = 0; break; }
                if (loop_continue) { loop_continue = 0; continue; }
                if (should_exit && !child_context) break;
            }
            loop_depth--;
            last_status = result;
            return result;
        }
        case AST_FOR: {
            StringVec values = {0};
            if (a->word_count) {
                for (size_t i = 0; i < a->word_count; i++) {
                    StringVec expanded = {0};
                    expand_word(a->words[i], &expanded);
                    for (size_t j = 0; j < expanded.n; j++) vec_push(&values, expanded.v[j]);
                    vec_free(&expanded);
                }
            } else {
                for (int i = 0; i < positional_count; i++) vec_push(&values, positional[i]);
            }
            loop_depth++;
            for (size_t i = 0; i < values.n; i++) {
                setenv(a->name, values.v[i], 1);
                loop_break = 0;
                loop_continue = 0;
                result = run_ast(a->right, child_context);
                if (loop_break) { loop_break = 0; break; }
                if (loop_continue) { loop_continue = 0; continue; }
                if (should_exit && !child_context) break;
            }
            loop_depth--;
            vec_free(&values);
            last_status = result;
            return result;
        }
        case AST_CASE: {
            StringVec subject = {0};
            expand_word(a->words[0], &subject);
            const char *value = subject.n ? subject.v[0] : "";
            result = 0;
            for (size_t i = 0; i < a->case_arm_count; i++) {
                int matched = 0;
                for (size_t j = 0; j < a->case_arms[i].pattern_count; j++) {
                    StringVec pattern = {0};
                    suppress_glob_expansion = 1;
                    expand_word(a->case_arms[i].patterns[j], &pattern);
                    suppress_glob_expansion = 0;
                    for (size_t k = 0; k < pattern.n; k++) {
                        if (fnmatch(pattern.v[k], value, 0) == 0) matched = 1;
                    }
                    vec_free(&pattern);
                    if (matched) break;
                }
                if (matched) {
                    result = run_ast(a->case_arms[i].body, child_context);
                    break;
                }
            }
            vec_free(&subject);
            last_status = result;
            return result;
        }
        case AST_SUBSHELL:
            if (child_context) {
                if (apply_redirections(a->redirs) < 0) return 1;
                result = run_ast(a->left, 1);
                last_status = result;
                return result;
            }
            {
                pid_t pid = fork();
                if (pid < 0) { perror("winksh: fork"); return 1; }
                if (pid == 0) {
                    setpgid(0, 0);
                    signal(SIGINT, SIG_DFL); signal(SIGQUIT, SIG_DFL); signal(SIGTSTP, SIG_DFL);
                    if (apply_redirections(a->redirs) < 0) _exit(1);
                    _exit(run_ast(a->left, 1) & 255);
                }
                setpgid(pid, pid);
                if (interactive_shell) tcsetpgrp(shell_terminal, pid);
                int status = 0;
                pid_t w;
                do { w = waitpid(pid, &status, WUNTRACED); } while (w < 0 && errno == EINTR && !interrupted);
                if (interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
                if (w < 0) result = 1;
                else if (WIFSTOPPED(status)) { job_add(pid, "subshell", 0); result = 128 + WSTOPSIG(status); }
                else result = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + (WIFSIGNALED(status) ? WTERMSIG(status) : 0);
                last_status = result;
                return result;
            }
        case AST_BG:
            if (child_context) {
                pid_t nested = fork();
                if (nested < 0) return 1;
                if (nested == 0) {
                    setpgid(0, 0);
                    _exit(run_ast(a->left, 1) & 255);
                }
                setpgid(nested, nested);
                last_background = nested;
                last_status = 0;
                return 0;
            }
            {
                pid_t pid = fork();
                if (pid < 0) { perror("winksh: fork"); return 1; }
                if (pid == 0) {
                    setpgid(0, 0);
                    signal(SIGINT, SIG_IGN);
                    signal(SIGQUIT, SIG_IGN);
                    _exit(run_ast(a->left, 1) & 255);
                }
                setpgid(pid, pid);
                int id = job_add(pid, "background command", 1);
                last_background = pid;
                printf("[%d] %ld\n", id, (long)pid);
                last_status = 0;
                return 0;
            }
    }
    return result;
}

static int execute_text(const char *line)
{
    parse_error = 0;
    Ast *a = parse_text(line);
    if (!a) return parse_error ? 2 : last_status;
    int result = run_ast(a, 0);
    ast_free(a);
    last_status = result;
    return result;
}

static char *history_expand(const char *line)
{
    if (line[0] != '!' || !history_count) return xstrdup(line);
    if (!strcmp(line, "!!")) return xstrdup(history[history_count-1]);
    if (line[1] && isdigit((unsigned char)line[1])) {
        char *end;
        long index = strtol(line+1, &end, 10);
        if (*end == 0 && index > 0 && (size_t)index <= history_count) return xstrdup(history[index-1]);
    }
    if (line[1] && line[1] != '!' && line[1] != '?') {
        for (size_t i = history_count; i > 0; i--) {
            if (!strncmp(history[i-1], line+1, strlen(line+1))) return xstrdup(history[i-1]);
        }
    }
    return xstrdup(line);
}

static int run_script(const char *path)
{
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "winksh: %s: %s\n", path, strerror(errno)); return 127; }
    char *previous_script_name = script_name;
    script_name = xstrdup(path);
    char *line = NULL;
    size_t linecap = 0, cap = 4096, len = 0;
    char *source = malloc(cap);
    if (!source) { fclose(f); return 125; }
    source[0] = 0;
    while (getline(&line, &linecap, f) >= 0) {
        size_t n = strlen(line);
        if (len + n + 1 >= cap) {
            while (len + n + 1 >= cap) cap *= 2;
            source = xrealloc(source, cap);
        }
        memcpy(source + len, line, n);
        len += n;
        source[len] = 0;
    }
    int read_error = ferror(f);
    free(line);
    fclose(f);
    int result = read_error ? 1 : execute_text(source);
    if (read_error) perror("winksh: read");
    free(source);
    free(script_name);
    script_name = previous_script_name;
    return result;
}

static void setup_signals(void)
{
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGINT, &sa, NULL);
    signal(SIGQUIT, SIG_IGN);
    if (interactive_shell) {
        signal(SIGTSTP, SIG_IGN);
        signal(SIGTTIN, SIG_IGN);
        signal(SIGTTOU, SIG_IGN);
    }
}

static void setup_job_control(void)
{
    if (!interactive_shell || !isatty(shell_terminal)) return;
    shell_terminal = STDIN_FILENO;

    pid_t current_group = getpgrp();
    pid_t foreground_group = tcgetpgrp(shell_terminal);

    if (foreground_group < 0) return;

    if (foreground_group != current_group) {
        shell_pgid = current_group;
        return;
    }

    shell_pgid = getpid();

    if (setpgid(shell_pgid, shell_pgid) < 0 &&
        errno != EACCES && errno != EPERM) {
        perror("winksh: setpgid");
        shell_pgid = getpgrp();
        return;
    }

    shell_pgid = getpgrp();

    if (tcsetpgrp(shell_terminal, shell_pgid) < 0 &&
        errno != ENOTTY && errno != EPERM) {
        perror("winksh: tcsetpgrp");
    }
}

static int pending_block_depth(const char *source)
{
    TokenVec tv = {0};
    suppress_lex_errors = 1;
    int lexed = lex_line(source, &tv);
    suppress_lex_errors = 0;
    if (lexed < 0) { tokenvec_free(&tv); return 1; }
    int depth = 0;
    int command_start = 1;
    for (size_t i = 0; i < tv.n; i++) {
        Token *t = &tv.v[i];
        if (t->type == TK_SEMI || t->type == TK_AND || t->type == TK_OR || t->type == TK_PIPE || t->type == TK_AMP) {
            command_start = 1;
            continue;
        }
        if (t->type != TK_WORD) { command_start = 0; continue; }
        if (command_start) {
            if (!strcmp(t->text, "if") || !strcmp(t->text, "for") || !strcmp(t->text, "while") || !strcmp(t->text, "until") || !strcmp(t->text, "case")) depth++;
            else if (!strcmp(t->text, "fi") || !strcmp(t->text, "done") || !strcmp(t->text, "esac")) depth--;
        }
        if (!strcmp(t->text, "then") || !strcmp(t->text, "do") || !strcmp(t->text, "else") || !strcmp(t->text, "fi") || !strcmp(t->text, "done")) command_start = 1;
        else command_start = 0;
    }
    tokenvec_free(&tv);
    return depth;
}

static void cleanup_shell(void)
{
    for (size_t i = 0; i < history_count; i++) free(history[i]);
    for (int i = 0; i < job_count; i++) free(jobs[i].command);
    for (int i = 0; i < directory_depth; i++) free(directory_stack[i]);
    for (int i = 0; i < positional_count; i++) free(positional[i]);
    free(positional);
    free(script_name);
}

int main(int argc, char **argv)
{
    int command_mode = 0;
    int force_interactive = 0;
    const char *command = NULL;
    const char *script = NULL;
    int arg_start = argc;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--version")) { puts("WinkShell " VERSION); return 0; }
        if (!strcmp(argv[i], "-i")) { force_interactive = 1; continue; }
        if (!strcmp(argv[i], "-c") && i + 1 < argc) {
            command_mode = 1;
            command = argv[++i];
            arg_start = i + 1;
            break;
        }
        if (!strcmp(argv[i], "--")) { if (i + 1 < argc) { script = argv[i+1]; arg_start = i+2; } break; }
        if (argv[i][0] == '-') continue;
        script = argv[i];
        arg_start = i + 1;
        break;
    }
    interactive_shell = force_interactive || (!command_mode && !script && isatty(STDIN_FILENO) && isatty(STDOUT_FILENO));
    if (interactive_shell) {
        if (authenticate() < 0) return 1;
    }
    if (!getenv("USER")) setenv("USER", "root", 1);
    if (!getenv("LOGNAME")) setenv("LOGNAME", getenv("USER"), 1);
    if (!getenv("HOME")) setenv("HOME", "/root", 1);
    if (!getenv("SHELL")) setenv("SHELL", "/bin/winksh", 1);
    if (!getenv("OPTIND")) setenv("OPTIND", "1", 1);
    if (!getenv("PATH")) setenv("PATH", "/bin:/sbin:/usr/bin:/usr/sbin", 1);
    if (!getenv("PWD")) {
        char cwd[PATH_MAX];
        if (getcwd(cwd, sizeof(cwd))) setenv("PWD", cwd, 1);
    }
    if (command_mode) {
        script_name = xstrdup(arg_start < argc ? argv[arg_start] : "winksh");
        if (arg_start < argc) {
            positional_count = argc - arg_start - 1;
            if (positional_count > 0) {
                positional = calloc((size_t)positional_count, sizeof(char *));
                for (int i = 0; i < positional_count; i++) positional[i] = xstrdup(argv[arg_start+1+i]);
            }
        }
    } else if (script) {
        script_name = xstrdup(script);
        positional_count = argc - arg_start;
        if (positional_count > 0) {
            positional = calloc((size_t)positional_count, sizeof(char *));
            for (int i = 0; i < positional_count; i++) positional[i] = xstrdup(argv[arg_start+i]);
        }
    } else script_name = xstrdup("winksh");
    setup_signals();
    setup_job_control();
    if (interactive_shell) {
        if (isatty(STDOUT_FILENO)) {
            const char *term = getenv("TERM");
            if (!term || strcmp(term, "dumb")) printf("\033]0;WinkLinuxC | WinkShell %s\007", VERSION);
        }
        if (!getenv("WINKSH_NO_BANNER")) {
            wink_print_logo();
            printf("WinkShell %s  |  built for WinkLinuxC\n\n", VERSION);
        }
        history_load();
    }
    int result = 0;
    if (command_mode) {
        result = execute_text(command ? command : "");
        if (should_exit) result = exit_status;
    } else if (script) {
        result = run_script(script);
        if (should_exit) result = exit_status;
    } else if (interactive_shell) {
        char line[MAX_LINE];
        while (!should_exit) {
            reap_jobs();
            char *prompt = make_prompt();
            int read_result = read_interactive_line(prompt, line, sizeof(line));
            free(prompt);
            if (read_result < 0) {
                if (job_count) {
                    puts("There are active jobs.");
                    continue;
                }
                break;
            }
            if (read_result == 0 || !line[0]) continue;
            size_t used = strlen(line);
            while (pending_block_depth(line) > 0 && used + 2 < sizeof(line)) {
                char continuation[MAX_LINE];
                int more = read_interactive_line("> ", continuation, sizeof(continuation));
                if (more <= 0) break;
                size_t add = strlen(continuation);
                if (used + add + 2 >= sizeof(line)) {
                    fprintf(stderr, "winksh: compound command too long\n");
                    break;
                }
                line[used++] = '\n';
                memcpy(line + used, continuation, add + 1);
                used += add;
            }
            char *expanded = history_expand(line);
            if (strcmp(expanded, line)) printf("%s\n", expanded);
            history_add(expanded);
            result = execute_text(expanded);
            free(expanded);
            if (should_exit) result = exit_status;
        }
    } else {
        char *line = NULL;
        size_t cap = 0;
        while (getline(&line, &cap, stdin) >= 0) {
            trim_newline(line);
            result = execute_text(line);
            if (should_exit) { result = exit_status; break; }
        }
        free(line);
    }
    cleanup_shell();
    return result & 255;
}
