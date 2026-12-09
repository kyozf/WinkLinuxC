#define _GNU_SOURCE
#include <ctype.h>
#include <arpa/inet.h>
#include <ifaddrs.h>
#include <netinet/in.h>
#include <net/if.h>
#include <strings.h>
#include <sys/statvfs.h>
#include <sys/sysinfo.h>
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
#define MAX_ALIASES 128
#define MAX_READONLY 128
#define MAX_FUNCTIONS 128
#define MAX_FUNCTION_DEPTH 64
#define MAX_ARRAYS 128
#define MAX_ARRAY_ITEMS 512
#define MAX_ALIAS_DEPTH 24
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
#define MAX_PROCESS_SUBSTITUTIONS 128
typedef struct {
    int fd;
    pid_t pid;
} ProcessSubstitution;
static ProcessSubstitution process_substitutions[MAX_PROCESS_SUBSTITUTIONS];
static size_t process_substitution_count = 0;
static int run_simple_depth = 0;
#define MAX_COMMAND_HASH 256
typedef struct {
    char *name;
    char *path;
} CommandHashEntry;
static CommandHashEntry command_hash[MAX_COMMAND_HASH];
static size_t command_hash_count = 0;
static size_t command_hash_next = 0;
static char *command_hash_path = NULL;
static int alias_depth = 0;
static int shell_errexit = 0;
static int shell_nounset = 0;
static int shell_noglob = 0;
static int shell_xtrace = 0;
static int shell_pipefail = 0;
static int errexit_suppressed = 0;
static int nounset_suppressed = 0;
static int expansion_error = 0;
static int trap_running = 0;
static int exit_trap_running = 0;
static char *exit_trap_command = NULL;
static char *signal_trap_commands[NSIG];
static volatile sig_atomic_t signal_trap_installed[NSIG];
static volatile sig_atomic_t signal_trap_pending[NSIG];
static char *readonly_variables[MAX_READONLY];
static size_t readonly_count = 0;

typedef struct {
    char *name;
    char *value;
} WinkAlias;

static WinkAlias aliases[MAX_ALIASES];
static size_t alias_count = 0;

typedef struct {
    int id;
    pid_t pgid;
    char *command;
    int running;
    int completed;
    int status;
} Job;

static Job jobs[MAX_JOBS];
static int job_count = 0;
static int next_job_id = 1;

static void on_signal(int sig)
{
    if (sig > 0 && sig < NSIG && signal_trap_installed[sig]) {
        signal_trap_pending[sig] = 1;
        return;
    }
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

static void history_ensure_path(void)
{
    if (history_path[0]) return;
    const char *home = getenv("HOME");
    if (home && *home)
        snprintf(history_path, sizeof(history_path), "%s/.winksh_history", home);
}

static void history_store(const char *line)
{
    if (!line || !*line) return;
    if (history_count && !strcmp(history[history_count-1], line)) return;
    if (history_count == MAX_HISTORY) {
        free(history[0]);
        memmove(history, history + 1, (MAX_HISTORY - 1) * sizeof(history[0]));
        history_count--;
    }
    history[history_count++] = xstrdup(line);
    history_pos = history_count;
}

static int history_write_file(void)
{
    history_ensure_path();
    if (!history_path[0]) return 0;
    FILE *file = fopen(history_path, "w");
    if (!file) {
        fprintf(stderr, "winksh: history: %s: %s\n", history_path, strerror(errno));
        return 1;
    }
    for (size_t i = 0; i < history_count; i++)
        if (fprintf(file, "%s\n", history[i]) < 0) {
            fclose(file);
            return 1;
        }
    int result = fclose(file) == 0 ? 0 : 1;
    return result;
}

static void history_add(const char *line)
{
    if (!line || !*line) return;
    history_ensure_path();
    if (history_count && !strcmp(history[history_count - 1], line)) return;
    history_store(line);
    if (history_path[0]) {
        FILE *file = fopen(history_path, "a");
        if (file) {
            fprintf(file, "%s\n", line);
            fclose(file);
        }
    }
}

static void history_read_file(void)
{
    history_ensure_path();
    if (!history_path[0]) return;
    FILE *file = fopen(history_path, "r");
    if (!file) return;
    char *line = NULL;
    size_t capacity = 0;
    while (getline(&line, &capacity, file) >= 0) {
        trim_newline(line);
        history_store(line);
    }
    free(line);
    fclose(file);
}

static int builtin_history(int argc, char **argv)
{
    if (argc == 1) {
        for (size_t i = 0; i < history_count; i++)
            printf("%5zu  %s\n", i + 1, history[i]);
        return 0;
    }
    if (!strcmp(argv[1], "-c")) {
        for (size_t i = 0; i < history_count; i++) free(history[i]);
        history_count = history_pos = 0;
        if (history_path[0] && unlink(history_path) < 0 && errno != ENOENT)
            return 1;
        return 0;
    }
    if (!strcmp(argv[1], "-w")) return history_write_file();
    if (!strcmp(argv[1], "-r")) { history_read_file(); return 0; }
    if (!strcmp(argv[1], "-a")) return 0;
    if (!strcmp(argv[1], "-d")) {
        if (argc != 3) {
            fprintf(stderr, "usage: history -d OFFSET\n");
            return 2;
        }
        char *end = NULL;
        long offset = strtol(argv[2], &end, 10);
        if (!end || *end || offset == 0) return 2;
        long index = offset > 0 ? offset - 1 : (long)history_count + offset;
        if (index < 0 || (size_t)index >= history_count) {
            fprintf(stderr, "winksh: history: offset out of range\n");
            return 1;
        }
        free(history[index]);
        memmove(&history[index], &history[index + 1],
                (history_count - (size_t)index - 1) * sizeof(history[0]));
        history_count--;
        history[history_count] = NULL;
        history_pos = history_count;
        return history_write_file();
    }
    if (!strcmp(argv[1], "-s")) {
        if (argc < 3) return 0;
        size_t needed = 1;
        for (int i = 2; i < argc; i++) needed += strlen(argv[i]) + (i > 2);
        char *line = calloc(needed, 1);
        if (!line) return 125;
        for (int i = 2; i < argc; i++) {
            if (i > 2) strcat(line, " ");
            strcat(line, argv[i]);
        }
        history_add(line);
        free(line);
        return 0;
    }
    char *end = NULL;
    long amount = strtol(argv[1], &end, 10);
    if (!end || *end || amount < 0) {
        fprintf(stderr, "usage: history [-c|-d OFFSET|-r|-w|-a|-s ARG ...|COUNT]\n");
        return 2;
    }
    size_t start = amount > 0 && (size_t)amount < history_count ? history_count - (size_t)amount : 0;
    for (size_t i = start; i < history_count; i++)
        printf("%5zu  %s\n", i + 1, history[i]);
    return 0;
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
        history_store(line);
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
    TK_HEREDOC, TK_HEREDOC_STRIP,
    TK_LPAREN, TK_RPAREN, TK_DSEMI
};

typedef struct {
    enum TokenType type;
    char *text;
    int flags;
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
    v->v[v->n].flags = 0;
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

static char *heredoc_decode_delimiter(const char *word, int *quoted)
{
    size_t length = strlen(word);
    char *result = calloc(length + 1, 1);
    if (!result)
        return NULL;
    size_t out = 0;
    int quote = 0;
    *quoted = 0;
    for (size_t i = 0; i < length; i++) {
        char c = word[i];
        if (c == '\\' && quote != '\'' && i + 1 < length) {
            *quoted = 1;
            result[out++] = word[++i];
            continue;
        }
        if (c == '\'' && quote != '"') {
            *quoted = 1;
            quote = quote == '\'' ? 0 : '\'';
            continue;
        }
        if (c == '"' && quote != '\'') {
            *quoted = 1;
            quote = quote == '"' ? 0 : '"';
            continue;
        }
        result[out++] = c;
    }
    result[out] = 0;
    return result;
}

static int heredoc_read_body(const char *source, size_t *position, const char *delimiter,
                             int strip_tabs, char **body_out)
{
    size_t capacity = 256;
    size_t length = 0;
    char *body = malloc(capacity);
    if (!body)
        return -1;
    body[0] = 0;
    size_t source_length = strlen(source);
    int found = 0;
    while (*position < source_length) {
        size_t line_start = *position;
        size_t line_end = line_start;
        while (line_end < source_length && source[line_end] != '\n')
            line_end++;
        size_t content_start = line_start;
        if (strip_tabs)
            while (content_start < line_end && source[content_start] == '\t')
                content_start++;
        size_t compare_length = line_end - content_start;
        if (compare_length == strlen(delimiter) && !memcmp(source + content_start, delimiter, compare_length)) {
            *position = line_end < source_length ? line_end + 1 : line_end;
            found = 1;
            break;
        }
        size_t append_start = strip_tabs ? content_start : line_start;
        size_t append_length = line_end - append_start;
        size_t newline = line_end < source_length ? 1 : 0;
        if (length > SIZE_MAX - append_length - newline - 1) {
            free(body);
            return -1;
        }
        size_t required = length + append_length + newline + 1;
        if (required > capacity) {
            while (capacity < required) {
                if (capacity > SIZE_MAX / 2) {
                    free(body);
                    return -1;
                }
                capacity *= 2;
            }
            body = xrealloc(body, capacity);
        }
        memcpy(body + length, source + append_start, append_length);
        length += append_length;
        if (newline)
            body[length++] = '\n';
        body[length] = 0;
        *position = line_end < source_length ? line_end + 1 : line_end;
    }
    if (!found) {
        free(body);
        return -1;
    }
    *body_out = body;
    return 0;
}

static int lex_line(const char *line, TokenVec *out)
{
    char *heredoc_delimiters[64] = {0};
    size_t heredoc_token_indices[64] = {0};
    int heredoc_strip[64] = {0};
    size_t heredoc_count = 0;
    int expect_heredoc = 0;
    int expect_strip = 0;
    size_t i = 0, n = strlen(line);
    while (i < n) {
        if (line[i] == '\n') {
            token_push(out, TK_SEMI, ";");
            i++;
            if (expect_heredoc) {
                if (!suppress_lex_errors) fprintf(stderr, "winksh: here-document requires a delimiter\n");
                for (size_t h = 0; h < heredoc_count; h++) free(heredoc_delimiters[h]);
                return -1;
            }
            for (size_t h = 0; h < heredoc_count; h++) {
                char *body = NULL;
                if (heredoc_read_body(line, &i, heredoc_delimiters[h], heredoc_strip[h], &body) < 0) {
                    if (!suppress_lex_errors) fprintf(stderr, "winksh: here-document ended before delimiter '%s'\n", heredoc_delimiters[h]);
                    for (size_t j = h; j < heredoc_count; j++) free(heredoc_delimiters[j]);
                    return -1;
                }
                size_t token_index = heredoc_token_indices[h];
                free(out->v[token_index].text);
                out->v[token_index].text = body;
                free(heredoc_delimiters[h]);
            }
            heredoc_count = 0;
            continue;
        }
        if (line[i] == '\r') { i++; continue; }
        if (isspace((unsigned char)line[i])) { i++; continue; }
        if (line[i] == '#') {
            while (i < n && line[i] != '\n') i++;
            continue;
        }
        if ((line[i] == '<' || line[i] == '>') && i + 1 < n && line[i+1] == '(') {
            size_t start = i;
            i += 2;
            int depth = 1;
            int quote = 0;
            while (i < n && depth > 0) {
                char c = line[i];
                if (c == '\\' && quote != '\'' && i + 1 < n) {
                    i += 2;
                    continue;
                }
                if (c == '\'' && quote != '"') quote = quote == '\'' ? 0 : '\'';
                else if (c == '"' && quote != '\'') quote = quote == '"' ? 0 : '"';
                else if (!quote && c == '(') depth++;
                else if (!quote && c == ')') depth--;
                i++;
            }
            if (depth != 0) {
                if (!suppress_lex_errors) fprintf(stderr, "winksh: unmatched process substitution\\n");
                return -1;
            }
            char *word = strndup(line + start, i - start);
            token_push(out, TK_WORD, word);
            free(word);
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
        if (line[i] == '<' && i + 2 < n && line[i+1] == '<' && line[i+2] == '-') {
            token_push(out, TK_HEREDOC_STRIP, "<<-"); i += 3; expect_heredoc = 1; expect_strip = 1; continue;
        }
        if (line[i] == '<' && i + 1 < n && line[i+1] == '<') {
            token_push(out, TK_HEREDOC, "<<"); i += 2; expect_heredoc = 1; expect_strip = 0; continue;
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
        int quote = 0, subdepth = 0, backtick = 0, parameter_depth = 0;
        while (i < n) {
            char c = line[i];
            if (!quote && !subdepth && !backtick && !parameter_depth &&
                (isspace((unsigned char)c) ||
                 (is_operator_start(c) && !((c == '<' || c == '>') && line[i+1] == '(')))) break;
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
            if (c == '$' && line[i+1] == '{' && quote != '\'' && !backtick) {
                parameter_depth++;
                if (len + 3 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = line[i++];
                word[len++] = line[i++];
                continue;
            }
            if (parameter_depth && c == '{') parameter_depth++;
            else if (parameter_depth && c == '}') parameter_depth--;
            if (!quote && !backtick && (c == '<' || c == '>') && i + 1 < n && line[i+1] == '(') {
                if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                word[len++] = c;
                word[len++] = '(';
                i += 2;
                int process_depth = 1;
                int process_quote = 0;
                while (i < n && process_depth > 0) {
                    char current = line[i];
                    if (current == '\\' && process_quote != '\'' && i + 1 < n) {
                        if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                        word[len++] = line[i++];
                        word[len++] = line[i++];
                        continue;
                    }
                    if (current == '\'' && process_quote != '"') process_quote = process_quote == '\'' ? 0 : '\'';
                    else if (current == '"' && process_quote != '\'') process_quote = process_quote == '"' ? 0 : '"';
                    else if (!process_quote && current == '(') process_depth++;
                    else if (!process_quote && current == ')') process_depth--;
                    if (len + 2 >= cap) { cap *= 2; word = xrealloc(word, cap); }
                    word[len++] = line[i++];
                }
                if (process_depth != 0) {
                    free(word);
                    if (!suppress_lex_errors) fprintf(stderr, "winksh: unmatched process substitution\n");
                    return -1;
                }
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
        if (expect_heredoc) {
            if (heredoc_count >= 64) {
                if (!suppress_lex_errors) fprintf(stderr, "winksh: too many here-documents\n");
                free(word);
                return -1;
            }
            int quoted = 0;
            char *delimiter = heredoc_decode_delimiter(word, &quoted);
            if (!delimiter || !*delimiter) {
                free(delimiter);
                if (!suppress_lex_errors) fprintf(stderr, "winksh: invalid here-document delimiter\n");
                free(word);
                return -1;
            }
            heredoc_delimiters[heredoc_count] = delimiter;
            heredoc_token_indices[heredoc_count] = out->n - 1;
            heredoc_strip[heredoc_count] = expect_strip;
            out->v[out->n - 1].flags = quoted;
            heredoc_count++;
            expect_heredoc = 0;
            expect_strip = 0;
        }
        free(word);
    }
    if (expect_heredoc || heredoc_count) {
        if (!suppress_lex_errors) fprintf(stderr, "winksh: unterminated here-document\n");
        for (size_t h = 0; h < heredoc_count; h++) free(heredoc_delimiters[h]);
        return -1;
    }
    return 0;
}

enum RedirType { RD_IN, RD_OUT, RD_APPEND, RD_ERR_OUT, RD_ERR_APPEND, RD_ERR_DUP, RD_BOTH_OUT, RD_BOTH_APPEND, RD_HERESTR, RD_HEREDOC, RD_HEREDOC_STRIP };

typedef struct Redir {
    enum RedirType type;
    char *target;
    int quoted;
    struct Redir *next;
} Redir;

enum AstType { AST_SIMPLE, AST_SUBSHELL, AST_PIPE, AST_AND, AST_OR, AST_LIST, AST_BG, AST_IF, AST_WHILE, AST_UNTIL, AST_FOR, AST_ARITH_FOR, AST_CASE, AST_FUNCTION, AST_GROUP, AST_SELECT, AST_CONDITION, AST_ARITH, AST_ARRAY_ASSIGN };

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
    char *name;
    Ast *body;
} WinkFunction;
static int valid_identifier(const char *s);
static void ast_add_word(Ast *a, const char *word);
static void ast_add_redir(Ast *a, enum RedirType type, const char *target);
static int run_ast(Ast *a, int child_context);

static WinkFunction functions[MAX_FUNCTIONS];
static size_t function_count = 0;
static int function_depth = 0;
static int function_return_pending = 0;
static int function_return_status = 0;
#define MAX_SOURCE_DEPTH 64
static int source_depth = 0;
static int source_return_pending = 0;
static int source_return_status = 0;
static int source_function_levels[MAX_SOURCE_DEPTH];
static struct EnvBackup *function_local_backup = NULL;

typedef struct {
    char *name;
    char **items;
    size_t count;
} WinkArray;

static WinkArray arrays[MAX_ARRAYS];
static size_t array_count = 0;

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

static void case_arm_add_pattern(CaseArm *arm, const char *pattern);

static Ast *ast_clone(const Ast *source)
{
    if (!source)
        return NULL;
    Ast *copy = ast_new(source->type);
    copy->name = source->name ? xstrdup(source->name) : NULL;
    copy->left = ast_clone(source->left);
    copy->right = ast_clone(source->right);
    copy->third = ast_clone(source->third);
    for (size_t i = 0; i < source->word_count; i++)
        ast_add_word(copy, source->words[i]);
    for (size_t i = 0; i < source->case_arm_count; i++) {
        const CaseArm *original = &source->case_arms[i];
        copy->case_arms = xrealloc(copy->case_arms, (copy->case_arm_count + 1) * sizeof(CaseArm));
        CaseArm *arm = &copy->case_arms[copy->case_arm_count++];
        memset(arm, 0, sizeof(*arm));
        for (size_t j = 0; j < original->pattern_count; j++)
            case_arm_add_pattern(arm, original->patterns[j]);
        arm->body = ast_clone(original->body);
    }
    for (Redir *r = source->redirs; r; r = r->next) {
        ast_add_redir(copy, r->type, r->target);
        copy->redirs_tail->quoted = r->quoted;
    }
    return copy;
}

static int function_find(const char *name)
{
    for (size_t i = 0; i < function_count; i++)
        if (!strcmp(functions[i].name, name))
            return (int)i;
    return -1;
}

static int function_store(const char *name, const Ast *body)
{
    if (!valid_identifier(name)) {
        fprintf(stderr, "winksh: function: invalid name: %s\n", name);
        return 1;
    }
    Ast *copy = ast_clone(body);
    int index = function_find(name);
    if (index >= 0) {
        ast_free(functions[index].body);
        functions[index].body = copy;
        return 0;
    }
    if (function_count >= MAX_FUNCTIONS) {
        ast_free(copy);
        fprintf(stderr, "winksh: function: function table full\n");
        return 1;
    }
    functions[function_count].name = xstrdup(name);
    functions[function_count].body = copy;
    function_count++;
    return 0;
}

static int function_remove(const char *name)
{
    int index = function_find(name);
    if (index < 0) {
        fprintf(stderr, "winksh: unset: %s: no such function\n", name);
        return 1;
    }
    free(functions[index].name);
    ast_free(functions[index].body);
    memmove(&functions[index], &functions[index + 1], (function_count - (size_t)index - 1) * sizeof(functions[0]));
    function_count--;
    return 0;
}

static void function_list(void)
{
    for (size_t i = 0; i < function_count; i++)
        printf("%s ()\n", functions[i].name);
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
           t == TK_ERR_DUP || t == TK_BOTH_OUT || t == TK_BOTH_APPEND || t == TK_HERESTR ||
           t == TK_HEREDOC || t == TK_HEREDOC_STRIP;
}

static int valid_identifier(const char *s);
static int readonly_contains(const char *name);
static long long arithmetic_value(const char *s, int *ok);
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
    return parser_word_is(p, "then") || parser_word_is(p, "elif") ||
           parser_word_is(p, "else") || parser_word_is(p, "fi") ||
           parser_word_is(p, "do") || parser_word_is(p, "done") ||
           parser_word_is(p, "esac") || parser_word_is(p, "}");
}

static int parser_expect_word(Parser *p, const char *word)
{
    if (!parser_word_is(p, word)) { p->error = 1; return 0; }
    p->pos++;
    return 1;
}

static Ast *parse_if_branch(Parser *p)
{
    if (!parser_word_is(p, "if") && !parser_word_is(p, "elif")) {
        p->error = 1;
        return NULL;
    }

    p->pos++;

    Ast *a = ast_new(AST_IF);
    a->left = parse_list(p, 0);

    if (!a->left || !parser_expect_word(p, "then")) {
        ast_free(a);
        return NULL;
    }

    a->right = parse_list(p, 0);

    if (!a->right) {
        p->error = 1;
        ast_free(a);
        return NULL;
    }

    if (parser_word_is(p, "elif")) {
        a->third = parse_if_branch(p);

        if (!a->third) {
            ast_free(a);
            return NULL;
        }
    } else if (parser_word_is(p, "else")) {
        p->pos++;
        a->third = parse_list(p, 0);

        if (!a->third) {
            p->error = 1;
            ast_free(a);
            return NULL;
        }
    }

    return a;
}

static Ast *parse_if(Parser *p)
{
    Ast *a = parse_if_branch(p);

    if (!a) return NULL;

    if (!parser_expect_word(p, "fi")) {
        ast_free(a);
        return NULL;
    }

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

static void arithmetic_for_append(char **buffer, size_t *length, size_t *capacity, const char *text)
{
    size_t amount = strlen(text);
    if (*length + amount + 1 > *capacity) {
        while (*length + amount + 1 > *capacity) *capacity *= 2;
        *buffer = xrealloc(*buffer, *capacity);
    }
    memcpy(*buffer + *length, text, amount);
    *length += amount;
    (*buffer)[*length] = 0;
}

static Ast *parse_arithmetic_for(Parser *p)
{
    p->pos += 2;
    Ast *a = ast_new(AST_ARITH_FOR);
    char *expressions[3];
    size_t lengths[3] = {0, 0, 0};
    size_t capacities[3] = {64, 64, 64};
    for (int i = 0; i < 3; i++) {
        expressions[i] = calloc(capacities[i], 1);
        if (!expressions[i]) {
            for (int j = 0; j < i; j++) free(expressions[j]);
            ast_free(a);
            return NULL;
        }
    }
    int depth = 2;
    int section = 0;
    while (p->pos < p->count && depth > 0) {
        Token *token = &p->tokens[p->pos++];
        if (token->type == TK_LPAREN) {
            depth++;
            arithmetic_for_append(&expressions[section], &lengths[section], &capacities[section], "(");
        } else if (token->type == TK_RPAREN) {
            depth--;
            if (depth > 1)
                arithmetic_for_append(&expressions[section], &lengths[section], &capacities[section], ")");
        } else if (token->type == TK_SEMI && depth == 2) {
            section++;
            if (section > 2) p->error = 1;
        } else {
            const char *value = NULL;
            if (token->type == TK_WORD) value = token->text;
            else if (token->type == TK_IN) value = "<";
            else if (token->type == TK_OUT) value = ">";
            else if (token->type == TK_AND) value = "&&";
            else if (token->type == TK_OR) value = "||";
            else if (token->type == TK_AMP) value = "&";
            else if (token->type == TK_PIPE) value = "|";
            else p->error = 1;
            if (value && section < 3)
                arithmetic_for_append(&expressions[section], &lengths[section], &capacities[section], value);
        }
        if (p->error) break;
    }
    if (depth != 0 || section != 2) p->error = 1;
    if (p->error) {
        for (int i = 0; i < 3; i++) free(expressions[i]);
        ast_free(a);
        return NULL;
    }
    for (int i = 0; i < 3; i++) {
        ast_add_word(a, expressions[i]);
        free(expressions[i]);
    }
    if (p->pos < p->count && p->tokens[p->pos].type == TK_SEMI) p->pos++;
    if (!parser_expect_word(p, "do")) { ast_free(a); return NULL; }
    a->right = parse_list(p, 0);
    if (!a->right || !parser_expect_word(p, "done")) { ast_free(a); return NULL; }
    return a;
}

static Ast *parse_for(Parser *p)
{
    p->pos++;
    if (p->pos + 1 < p->count && p->tokens[p->pos].type == TK_LPAREN &&
        p->tokens[p->pos + 1].type == TK_LPAREN)
        return parse_arithmetic_for(p);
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

static Ast *parse_function_definition(Parser *p)
{
    char *name = NULL;
    int keyword_form = parser_word_is(p, "function");
    if (keyword_form) {
        p->pos++;
        if (p->pos >= p->count || p->tokens[p->pos].type != TK_WORD || !valid_identifier(p->tokens[p->pos].text)) {
            p->error = 1;
            return NULL;
        }
        name = xstrdup(p->tokens[p->pos++].text);
        if (p->pos < p->count && p->tokens[p->pos].type == TK_LPAREN) {
            p->pos++;
            if (p->pos >= p->count || p->tokens[p->pos].type != TK_RPAREN) {
                free(name);
                p->error = 1;
                return NULL;
            }
            p->pos++;
        }
    } else {
        if (p->pos + 2 >= p->count || p->tokens[p->pos].type != TK_WORD ||
            !valid_identifier(p->tokens[p->pos].text) ||
            p->tokens[p->pos+1].type != TK_LPAREN ||
            p->tokens[p->pos+2].type != TK_RPAREN)
            return NULL;
        name = xstrdup(p->tokens[p->pos].text);
        p->pos += 3;
    }
    if (!parser_word_is(p, "{")) {
        free(name);
        p->error = 1;
        return NULL;
    }
    p->pos++;
    Ast *body = parse_list(p, 0);
    if (!body || !parser_word_is(p, "}")) {
        free(name);
        ast_free(body);
        p->error = 1;
        return NULL;
    }
    p->pos++;
    Ast *function = ast_new(AST_FUNCTION);
    function->name = name;
    function->left = body;
    return function;
}

static Ast *parse_select(Parser *p)
{
    p->pos++;
    if (p->pos >= p->count || p->tokens[p->pos].type != TK_WORD || !valid_identifier(p->tokens[p->pos].text)) {
        p->error = 1;
        return NULL;
    }
    Ast *a = ast_new(AST_SELECT);
    a->name = xstrdup(p->tokens[p->pos++].text);
    if (parser_word_is(p, "in")) {
        p->pos++;
        while (p->pos < p->count && p->tokens[p->pos].type == TK_WORD && !parser_word_is(p, "do"))
            ast_add_word(a, p->tokens[p->pos++].text);
    }
    if (p->pos < p->count && p->tokens[p->pos].type == TK_SEMI)
        p->pos++;
    if (!parser_expect_word(p, "do")) {
        ast_free(a);
        return NULL;
    }
    a->right = parse_list(p, 0);
    if (!a->right || !parser_expect_word(p, "done")) {
        ast_free(a);
        return NULL;
    }
    return a;
}

static Ast *parse_brace_group(Parser *p)
{
    p->pos++;
    Ast *a = ast_new(AST_GROUP);
    a->left = parse_list(p, 0);
    if (!a->left || !parser_word_is(p, "}")) {
        ast_free(a);
        p->error = 1;
        return NULL;
    }
    p->pos++;
    return a;
}

static Ast *parse_condition(Parser *p)
{
    p->pos++;
    Ast *a = ast_new(AST_CONDITION);
    int parens = 0;
    while (p->pos < p->count) {
        Token *token = &p->tokens[p->pos++];
        if (token->type == TK_WORD && !strcmp(token->text, "]]")) {
            if (parens != 0) {
                p->error = 1;
                ast_free(a);
                return NULL;
            }
            if (!a->word_count) {
                p->error = 1;
                ast_free(a);
                return NULL;
            }
            return a;
        }
        if (token->type == TK_WORD) {
            ast_add_word(a, token->text);
        } else if (token->type == TK_AND) {
            ast_add_word(a, "&&");
        } else if (token->type == TK_OR) {
            ast_add_word(a, "||");
        } else if (token->type == TK_LPAREN) {
            parens++;
            ast_add_word(a, "(");
        } else if (token->type == TK_RPAREN) {
            if (parens <= 0) {
                p->error = 1;
                ast_free(a);
                return NULL;
            }
            parens--;
            ast_add_word(a, ")");
        } else {
            p->error = 1;
            ast_free(a);
            return NULL;
        }
    }
    p->error = 1;
    ast_free(a);
    return NULL;
}

static Ast *parse_arithmetic_command(Parser *p)
{
    p->pos += 2;
    Ast *a = ast_new(AST_ARITH);
    int depth = 2;
    while (p->pos < p->count) {
        Token *token = &p->tokens[p->pos++];
        if (token->type == TK_LPAREN) {
            depth++;
            ast_add_word(a, "(");
        } else if (token->type == TK_RPAREN) {
            depth--;
            if (depth == 0)
                return a;
            if (depth > 1)
                ast_add_word(a, ")");
        } else if (token->type == TK_WORD) {
            ast_add_word(a, token->text);
        } else if (token->type == TK_AND) {
            ast_add_word(a, "&&");
        } else if (token->type == TK_OR) {
            ast_add_word(a, "||");
        } else if (token->type == TK_OUT || token->type == TK_IN) {
            const char *operator_text = token->type == TK_OUT ? ">" : "<";
            if (p->pos < p->count && p->tokens[p->pos].type == token->type) {
                p->pos++;
                ast_add_word(a, token->type == TK_OUT ? ">>" : "<<");
            } else if (p->pos < p->count && p->tokens[p->pos].type == TK_WORD &&
                       p->tokens[p->pos].text[0] == '=' &&
                       (!p->tokens[p->pos].text[1] || isdigit((unsigned char)p->tokens[p->pos].text[1]) ||
                        isalpha((unsigned char)p->tokens[p->pos].text[1]) || p->tokens[p->pos].text[1] == '$')) {
                char *combined = NULL;
                if (asprintf(&combined, "%s=", operator_text) < 0) combined = NULL;
                if (!combined) { ast_free(a); return NULL; }
                ast_add_word(a, combined);
                if (p->tokens[p->pos].text[1]) {
                    char *remainder = xstrdup(p->tokens[p->pos].text + 1);
                    ast_add_word(a, remainder);
                    free(remainder);
                }
                free(combined);
                p->pos++;
            } else {
                ast_add_word(a, operator_text);
            }
        } else {
            p->error = 1;
            ast_free(a);
            return NULL;
        }
    }
    p->error = 1;
    ast_free(a);
    return NULL;
}

static Ast *parse_command(Parser *p)
{
    if (parser_word_is(p, "function") ||
        (p->pos + 2 < p->count && p->tokens[p->pos].type == TK_WORD &&
         p->tokens[p->pos+1].type == TK_LPAREN && p->tokens[p->pos+2].type == TK_RPAREN)) {
        return parse_function_definition(p);
    }
    if (p->pos + 1 < p->count && p->tokens[p->pos].type == TK_WORD && p->tokens[p->pos+1].type == TK_LPAREN) {
        const char *equal = strchr(p->tokens[p->pos].text, '=');
        if (equal && equal[1] == '\0') {
            char *name = strndup(p->tokens[p->pos].text, (size_t)(equal - p->tokens[p->pos].text));
            if (valid_identifier(name)) {
                Ast *array = ast_new(AST_ARRAY_ASSIGN);
                array->name = name;
                p->pos += 2;
                while (p->pos < p->count && p->tokens[p->pos].type == TK_WORD)
                    ast_add_word(array, p->tokens[p->pos++].text);
                if (p->pos >= p->count || p->tokens[p->pos].type != TK_RPAREN) {
                    p->error = 1;
                    ast_free(array);
                    return NULL;
                }
                p->pos++;
                return array;
            }
            free(name);
        }
    }
    if (parser_word_is(p, "select")) return parse_select(p);
    if (parser_word_is(p, "[[")) return parse_condition(p);
    if (p->pos + 1 < p->count && p->tokens[p->pos].type == TK_LPAREN && p->tokens[p->pos+1].type == TK_LPAREN)
        return parse_arithmetic_command(p);
    if (parser_word_is(p, "{")) return parse_brace_group(p);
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
                case TK_HEREDOC: rt = RD_HEREDOC; break;
                case TK_HEREDOC_STRIP: rt = RD_HEREDOC_STRIP; break;
                default: p->error = 1; ast_free(a); return NULL;
            }
            ast_add_redir(a, rt, target);
            if (rt == RD_HEREDOC || rt == RD_HEREDOC_STRIP)
                a->redirs_tail->quoted = p->tokens[p->pos - 1].flags;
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

static char *join_three(const char *left, const char *middle, const char *right)
{
    size_t a = strlen(left), b = strlen(middle), c = strlen(right);
    if (a > SIZE_MAX - b || a + b > SIZE_MAX - c - 1)
        return NULL;
    char *result = malloc(a + b + c + 1);
    if (!result)
        return NULL;
    memcpy(result, left, a);
    memcpy(result + a, middle, b);
    memcpy(result + a + b, right, c + 1);
    return result;
}

static int brace_integer(const char *text, long long *value, int *width)
{
    if (!text || !*text)
        return 0;
    const char *digits = text;
    int negative = 0;
    if (*digits == '-' || *digits == '+') {
        negative = *digits == '-';
        digits++;
    }
    if (!*digits)
        return 0;
    int count = 0;
    while (*digits) {
        if (!isdigit((unsigned char)*digits))
            return 0;
        count++;
        digits++;
    }
    errno = 0;
    char *end = NULL;
    long long parsed = strtoll(text, &end, 10);
    if (errno || !end || *end)
        return 0;
    *value = parsed;
    *width = count;
    (void)negative;
    return 1;
}

static int brace_expand_range(const char *body, StringVec *alternatives)
{
    const char *first = strstr(body, "..");
    if (!first)
        return 0;
    const char *second = strstr(first + 2, "..");
    char *start_text = strndup(body, (size_t)(first - body));
    char *end_text = strndup(first + 2, (size_t)((second ? second : body + strlen(body)) - (first + 2)));
    const char *step_text = second ? second + 2 : NULL;
    long long start_number = 0, end_number = 0, step_number = 0;
    int start_width = 0, end_width = 0, unused_width = 0;
    int start_numeric = brace_integer(start_text, &start_number, &start_width);
    int end_numeric = brace_integer(end_text, &end_number, &end_width);
    if (start_numeric && end_numeric) {
        long long step = start_number <= end_number ? 1 : -1;
        if (step_text) {
            if (!brace_integer(step_text, &step_number, &unused_width) || step_number == 0) {
                free(start_text);
                free(end_text);
                return -1;
            }
            if (step_number == LLONG_MIN)
                step_number = LLONG_MAX;
            else if (step_number < 0)
                step_number = -step_number;
            step = start_number <= end_number ? step_number : -step_number;
        }
        unsigned long long distance = start_number <= end_number
            ? (unsigned long long)end_number - (unsigned long long)start_number
            : (unsigned long long)start_number - (unsigned long long)end_number;
        if (distance / (step < 0 ? -step : step) > 2048) {
            free(start_text);
            free(end_text);
            return -1;
        }
        int padded = (start_width > 1 && start_text[(start_text[0] == '-' || start_text[0] == '+') ? 1 : 0] == '0') ||
                     (end_width > 1 && end_text[(end_text[0] == '-' || end_text[0] == '+') ? 1 : 0] == '0');
        int width = start_width > end_width ? start_width : end_width;
        for (long long current = start_number;
             step > 0 ? current <= end_number : current >= end_number;) {
            char buffer[96];
            if (padded) {
                unsigned long long magnitude = (unsigned long long)(current < 0 ? -(current + 1) + 1 : current);
                snprintf(buffer, sizeof(buffer), "%s%0*llu", current < 0 ? "-" : "", width, magnitude);
            } else {
                snprintf(buffer, sizeof(buffer), "%lld", current);
            }
            vec_push(alternatives, buffer);
            if (alternatives->n > 2048 ||
                (step > 0 && current > LLONG_MAX - step) ||
                (step < 0 && current < LLONG_MIN - step))
                break;
            current += step;
        }
        free(start_text);
        free(end_text);
        return alternatives->n > 2048 ? -1 : 1;
    }
    if (strlen(start_text) == 1 && strlen(end_text) == 1 &&
        isalpha((unsigned char)start_text[0]) && isalpha((unsigned char)end_text[0])) {
        int step = start_text[0] <= end_text[0] ? 1 : -1;
        if (step_text) {
            long long requested = 0;
            if (!brace_integer(step_text, &requested, &unused_width) || requested == 0) {
                free(start_text);
                free(end_text);
                return -1;
            }
            if (requested == LLONG_MIN) requested = LLONG_MAX;
            else if (requested < 0) requested = -requested;
            if (requested > 256) requested = 256;
            step = step > 0 ? (int)requested : -(int)requested;
        }
        for (int current = (unsigned char)start_text[0], finish = (unsigned char)end_text[0];
             step > 0 ? current <= finish : current >= finish;
             current += step) {
            char value[2] = {(char)current, 0};
            vec_push(alternatives, value);
            if (alternatives->n > 2048)
                break;
        }
        free(start_text);
        free(end_text);
        return alternatives->n > 2048 ? -1 : 1;
    }
    free(start_text);
    free(end_text);
    return 0;
}

static int brace_find_expansion(const char *word, size_t *open_out, size_t *close_out)
{
    int quote = 0;
    for (size_t i = 0; word[i]; i++) {
        if (word[i] == '\\' && quote != '\'') {
            if (word[i + 1]) i++;
            continue;
        }
        if (word[i] == '\'' && quote != '"') {
            quote = quote == '\'' ? 0 : '\'';
            continue;
        }
        if (word[i] == '"' && quote != '\'') {
            quote = quote == '"' ? 0 : '"';
            continue;
        }
        if (quote || word[i] != '{')
            continue;
        size_t close = i + 1;
        int depth = 1;
        int inner_quote = 0;
        int has_comma = 0;
        while (word[close] && depth) {
            char c = word[close];
            if (c == '\\' && inner_quote != '\'' && word[close + 1]) {
                close += 2;
                continue;
            }
            if (c == '\'' && inner_quote != '"') inner_quote = inner_quote == '\'' ? 0 : '\'';
            else if (c == '"' && inner_quote != '\'') inner_quote = inner_quote == '"' ? 0 : '"';
            else if (!inner_quote && c == '{') depth++;
            else if (!inner_quote && c == '}') depth--;
            else if (!inner_quote && depth == 1 && c == ',') has_comma = 1;
            if (depth) close++;
        }
        if (depth || !close)
            return 0;
        char *body = strndup(word + i + 1, close - i - 1);
        StringVec range = {0};
        int is_range = brace_expand_range(body, &range);
        int valid = has_comma || is_range != 0;
        vec_free(&range);
        free(body);
        if (valid) {
            *open_out = i;
            *close_out = close;
            return 1;
        }
        i = close;
    }
    return 0;
}

static int brace_expand_recursive(const char *word, StringVec *out, int depth)
{
    if (depth > 16 || out->n > 2048)
        return -1;
    size_t open = 0, close = 0;
    if (!brace_find_expansion(word, &open, &close)) {
        vec_push(out, word);
        return 0;
    }
    char *prefix = strndup(word, open);
    char *suffix = xstrdup(word + close + 1);
    char *body = strndup(word + open + 1, close - open - 1);
    if (!prefix || !suffix || !body) {
        free(prefix);
        free(suffix);
        free(body);
        return -1;
    }
    StringVec alternatives = {0};
    int ranged = brace_expand_range(body, &alternatives);
    if (ranged < 0) {
        free(prefix);
        free(suffix);
        free(body);
        vec_free(&alternatives);
        return -1;
    }
    if (ranged == 0) {
        size_t start = 0;
        int nested = 0;
        int quote = 0;
        for (size_t i = 0; ; i++) {
            char c = body[i];
            if (c == '\\' && quote != '\'' && c && body[i + 1]) { i++; continue; }
            if (c == '\'' && quote != '"') quote = quote == '\'' ? 0 : '\'';
            else if (c == '"' && quote != '\'') quote = quote == '"' ? 0 : '"';
            else if (!quote && c == '{') nested++;
            else if (!quote && c == '}') nested--;
            if (!c || (!quote && nested == 0 && c == ',')) {
                char *part = strndup(body + start, i - start);
                vec_push(&alternatives, part);
                free(part);
                start = i + 1;
                if (!c) break;
            }
        }
    }
    int result = 0;
    for (size_t i = 0; i < alternatives.n; i++) {
        char *combined = join_three(prefix, alternatives.v[i], suffix);
        if (!combined || brace_expand_recursive(combined, out, depth + 1) < 0) {
            free(combined);
            result = -1;
            break;
        }
        free(combined);
    }
    free(prefix);
    free(suffix);
    free(body);
    vec_free(&alternatives);
    return result;
}

static int array_find(const char *name)
{
    for (size_t i = 0; i < array_count; i++)
        if (!strcmp(arrays[i].name, name))
            return (int)i;
    return -1;
}

static int array_create(const char *name)
{
    if (!valid_identifier(name))
        return -1;
    int index = array_find(name);
    if (index >= 0)
        return index;
    if (array_count >= MAX_ARRAYS)
        return -1;
    arrays[array_count].name = xstrdup(name);
    arrays[array_count].items = NULL;
    arrays[array_count].count = 0;
    return (int)array_count++;
}

static void array_clear_items(WinkArray *array)
{
    for (size_t i = 0; i < array->count; i++)
        free(array->items[i]);
    free(array->items);
    array->items = NULL;
    array->count = 0;
}

static int array_replace(const char *name, const StringVec *values)
{
    if (readonly_contains(name)) {
        fprintf(stderr, "winksh: %s: readonly variable\n", name);
        return 1;
    }
    int index = array_create(name);
    if (index < 0)
        return 1;
    WinkArray *array = &arrays[index];
    array_clear_items(array);
    if (values->n > 0) {
        array->items = calloc(values->n, sizeof(char *));
        if (!array->items)
            return 125;
        for (size_t i = 0; i < values->n; i++)
            array->items[i] = xstrdup(values->v[i]);
        array->count = values->n;
    }
    return 0;
}

static int array_set(const char *name, size_t item, const char *value)
{
    if (readonly_contains(name)) {
        fprintf(stderr, "winksh: %s: readonly variable\n", name);
        return 1;
    }
    if (item >= MAX_ARRAY_ITEMS)
        return 1;
    int index = array_create(name);
    if (index < 0)
        return 1;
    WinkArray *array = &arrays[index];
    if (item >= array->count) {
        size_t old_count = array->count;
        char **grown = realloc(array->items, (item + 1) * sizeof(char *));
        if (!grown)
            return 125;
        array->items = grown;
        for (size_t i = old_count; i <= item; i++)
            array->items[i] = xstrdup("");
        array->count = item + 1;
    }
    char *replacement = xstrdup(value);
    free(array->items[item]);
    array->items[item] = replacement;
    return 0;
}

static char *array_join(const WinkArray *array, const char *separator)
{
    size_t separator_length = strlen(separator);
    size_t length = 1;
    for (size_t i = 0; i < array->count; i++) {
        length += strlen(array->items[i]);
        if (i)
            length += separator_length;
    }
    char *value = calloc(1, length);
    if (!value)
        return xstrdup("");
    for (size_t i = 0; i < array->count; i++) {
        if (i)
            strcat(value, separator);
        strcat(value, array->items[i]);
    }
    return value;
}

static char *array_parameter_value(const char *expression)
{
    int want_length = expression[0] == '#';
    if (want_length)
        expression++;
    const char *open = strchr(expression, '[');
    size_t name_length = open ? (size_t)(open - expression) : strlen(expression);
    if (name_length == 0 || name_length >= 256)
        return NULL;
    char name[256];
    memcpy(name, expression, name_length);
    name[name_length] = 0;
    if (!valid_identifier(name))
        return NULL;
    int index = array_find(name);
    if (index < 0)
        return NULL;
    const WinkArray *array = &arrays[index];
    if (!open)
        return want_length ? xstrdup("0") : xstrdup(array->count ? array->items[0] : "");
    const char *close = strchr(open + 1, ']');
    if (!close || close[1])
        return NULL;
    char item[64];
    size_t item_length = (size_t)(close - open - 1);
    if (item_length == 0 || item_length >= sizeof(item))
        return NULL;
    memcpy(item, open + 1, item_length);
    item[item_length] = 0;
    if (want_length) {
        char number[32];
        if (!strcmp(item, "@") || !strcmp(item, "*"))
            snprintf(number, sizeof(number), "%zu", array->count);
        else {
            char *end;
            long position = strtol(item, &end, 10);
            size_t length = 0;
            if (*item && !*end && position >= 0 && (size_t)position < array->count)
                length = strlen(array->items[position]);
            snprintf(number, sizeof(number), "%zu", length);
        }
        return xstrdup(number);
    }
    if (!strcmp(item, "@") || !strcmp(item, "*")) {
        const char *ifs = getenv("IFS");
        return array_join(array, ifs && *ifs ? (char[2]){ifs[0], 0} : " ");
    }
    char *end;
    long position = strtol(item, &end, 10);
    if (!*item || *end || position < 0 || (size_t)position >= array->count)
        return xstrdup("");
    return xstrdup(array->items[position]);
}

static int parse_array_assignment(const char *word, char **name_out, size_t *index_out, const char **value_out)
{
    const char *equal = strchr(word, '=');
    if (!equal)
        return 0;
    const char *close = equal;
    const char *open = NULL;
    while (close > word) {
        close--;
        if (*close == ']') {
            const char *candidate = close;
            while (candidate > word && *candidate != '[')
                candidate--;
            if (*candidate == '[' && candidate < close) {
                open = candidate;
                break;
            }
        }
    }
    if (!open || close != equal - 1)
        return 0;
    char *name = strndup(word, (size_t)(open - word));
    if (!valid_identifier(name)) {
        free(name);
        return 0;
    }
    char *index_text = strndup(open + 1, (size_t)(close - open - 1));
    int ok = 0;
    long long parsed = arithmetic_value(index_text, &ok);
    free(index_text);
    if (!ok || parsed < 0 || parsed >= MAX_ARRAY_ITEMS) {
        fprintf(stderr, "winksh: %s: invalid array index\n", name);
        free(name);
        return -1;
    }
    *name_out = name;
    *index_out = (size_t)parsed;
    *value_out = equal + 1;
    return 1;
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
    if (!suppress_glob_expansion && !shell_noglob && !quoted && (c == '*' || c == '?' || c == '[')) b->glob_active = 1;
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
static char *process_substitution_path(const char *command, int write_to_command);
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
        if (shell_nounset && !nounset_suppressed) {
            fprintf(stderr, "winksh: positional parameter $%d is unset\n", k);
            expansion_error = 1;
            last_status = 1;
        }
        return xstrdup("");
    }
    int array_index = array_find(name);
    if (array_index >= 0)
        return xstrdup(arrays[array_index].count ? arrays[array_index].items[0] : "");
    const char *v = getenv(name);
    if (!v && shell_nounset && !nounset_suppressed && name[0] && (isalpha((unsigned char)name[0]) || name[0] == '_')) {
        fprintf(stderr, "winksh: %s: unbound variable\n", name);
        last_status = 1;
        expansion_error = 1;
    }
    return xstrdup(v ? v : "");
}

static int is_var_start(char c)
{
    return isalpha((unsigned char)c) || c == '_';
}

static int parameter_is_set(const char *name)
{
    if (!strcmp(name, "?") || !strcmp(name, "$") || !strcmp(name, "!") ||
        !strcmp(name, "#") || !strcmp(name, "0") || !strcmp(name, "@") || !strcmp(name, "*"))
        return 1;
    if (name[0] && !name[1] && isdigit((unsigned char)name[0]))
        return name[0] == '0' || name[0] - '0' <= positional_count;
    if (array_find(name) >= 0)
        return 1;
    return getenv(name) != NULL;
}

static char *parameter_lookup(const char *name)
{
    char *array_value = array_parameter_value(name);
    return array_value ? array_value : parameter_value(name);
}

static char *parameter_substring(const char *value, const char *offset_text, const char *length_text)
{
    int ok = 0;
    long long offset = arithmetic_value(offset_text, &ok);
    if (!ok)
        return xstrdup("");
    long long total = (long long)strlen(value);
    long long start = offset < 0 ? total + offset : offset;
    if (start < 0) start = 0;
    if (start > total) start = total;
    long long end = total;
    if (length_text && *length_text) {
        long long amount = arithmetic_value(length_text, &ok);
        if (!ok)
            return xstrdup("");
        if (amount < 0)
            end = total + amount;
        else
            end = start + amount;
    }
    if (end < start) end = start;
    if (end > total) end = total;
    return strndup(value + start, (size_t)(end - start));
}

static char *parameter_remove_pattern(const char *value, const char *pattern, int prefix, int longest)
{
    size_t length = strlen(value);
    if (prefix) {
        if (longest) {
            for (size_t cut = length + 1; cut > 0; cut--) {
                size_t amount = cut - 1;
                char *candidate = strndup(value, amount);
                int match = fnmatch(pattern, candidate, 0) == 0;
                free(candidate);
                if (match)
                    return xstrdup(value + amount);
            }
        } else {
            for (size_t amount = 0; amount <= length; amount++) {
                char *candidate = strndup(value, amount);
                int match = fnmatch(pattern, candidate, 0) == 0;
                free(candidate);
                if (match)
                    return xstrdup(value + amount);
            }
        }
    } else {
        if (longest) {
            for (size_t start = 0; start <= length; start++) {
                if (fnmatch(pattern, value + start, 0) == 0)
                    return strndup(value, start);
            }
        } else {
            for (size_t start = length + 1; start > 0; start--) {
                size_t position = start - 1;
                if (fnmatch(pattern, value + position, 0) == 0)
                    return strndup(value, position);
            }
        }
    }
    return xstrdup(value);
}

static char *parameter_replace_pattern(const char *value, const char *pattern,
                                       const char *replacement, int global)
{
    size_t input_length = strlen(value);
    size_t pattern_length = strlen(pattern);
    size_t replacement_length = strlen(replacement);
    size_t capacity = input_length + replacement_length + 16;
    char *output = malloc(capacity);
    if (!output)
        return NULL;
    size_t out = 0;
    size_t position = 0;
    int replaced = 0;
    while (position <= input_length) {
        size_t match_length = 0;
        for (size_t candidate_length = input_length - position + 1; candidate_length > 0; candidate_length--) {
            size_t amount = candidate_length - 1;
            char *candidate = strndup(value + position, amount);
            int match = fnmatch(pattern, candidate, 0) == 0;
            free(candidate);
            if (match && amount > 0) {
                match_length = amount;
                break;
            }
        }
        if (!replaced || global) {
            if (match_length) {
                if (out + replacement_length + 1 > capacity) {
                    capacity = (out + replacement_length + 1) * 2;
                    output = xrealloc(output, capacity);
                }
                memcpy(output + out, replacement, replacement_length);
                out += replacement_length;
                position += match_length;
                replaced = 1;
                continue;
            }
        }
        if (position >= input_length)
            break;
        if (out + 2 > capacity) {
            capacity *= 2;
            output = xrealloc(output, capacity);
        }
        output[out++] = value[position++];
    }
    output[out] = 0;
    (void)pattern_length;
    return output;
}

static char *parameter_case_convert(const char *value, const char *pattern, int upper, int all)
{
    char *result = xstrdup(value);
    int changed = 0;
    for (size_t i = 0; result[i]; i++) {
        char character[2] = {result[i], 0};
        if (pattern && *pattern && fnmatch(pattern, character, 0) != 0)
            continue;
        if (upper && islower((unsigned char)result[i])) {
            result[i] = (char)toupper((unsigned char)result[i]);
            changed = 1;
        } else if (!upper && isupper((unsigned char)result[i])) {
            result[i] = (char)tolower((unsigned char)result[i]);
            changed = 1;
        }
        if (!all && changed)
            break;
    }
    return result;
}

static char *parameter_braced_value(char *expression)
{
    if (expression[0] == '#') {
        char *name = expression + 1;
        char *array_value = array_parameter_value(expression);
        if (array_value)
            return array_value;
        char *current = parameter_lookup(name);
        char number[64];
        snprintf(number, sizeof(number), "%zu", strlen(current));
        free(current);
        return xstrdup(number);
    }
    if (expression[0] == '!') {
        const char *referenced = getenv(expression + 1);
        if (referenced)
            return parameter_lookup(referenced);
        return xstrdup("");
    }
    size_t length = strlen(expression);
    size_t operator_position = length;
    char operator_kind = 0;
    int colon_form = 0;
    for (size_t i = 1; i < length; i++) {
        if (expression[i] == ':' && strchr("-+=?", expression[i+1]) && expression[i+1]) {
            operator_position = i;
            operator_kind = expression[i+1];
            colon_form = 1;
            break;
        }
        if (strchr("-+=?", expression[i]) && expression[i] && !isspace((unsigned char)expression[i - 1])) {
            if (expression[i] == '-' || expression[i] == '+' || expression[i] == '=' || expression[i] == '?') {
                operator_position = i;
                operator_kind = expression[i];
                break;
            }
        }
    }
    if (operator_kind) {
        char saved = expression[operator_position];
        expression[operator_position] = 0;
        int is_set = parameter_is_set(expression);
        char *current = parameter_lookup(expression);
        expression[operator_position] = saved;
        const char *fallback = expression + operator_position + (colon_form ? 2 : 1);
        int empty = !*current;
        int use_default = colon_form ? (!is_set || empty) : !is_set;
        int use_alternate = colon_form ? (is_set && !empty) : is_set;
        if (operator_kind == '-' && use_default) {
            free(current);
            return xstrdup(fallback);
        }
        if (operator_kind == '+' && use_alternate) {
            free(current);
            return xstrdup(fallback);
        }
        if (operator_kind == '+') {
            free(current);
            return xstrdup("");
        }
        if (operator_kind == '=' && use_default) {
            expression[operator_position] = 0;
            if (readonly_contains(expression) || setenv(expression, fallback, 1) < 0) {
                fprintf(stderr, "winksh: %s: cannot assign default value\\n", expression);
                expansion_error = 1;
                last_status = 1;
            }
            expression[operator_position] = saved;
            free(current);
            return xstrdup(fallback);
        }
        if (operator_kind == '?' && use_default) {
            fprintf(stderr, "winksh: %s\\n", *fallback ? fallback : "parameter is unset or empty");
            expansion_error = 1;
            last_status = 1;
            free(current);
            return xstrdup("");
        }
        return current;
    }
    char *substring = strchr(expression, ':');
    if (substring) {
        *substring++ = 0;
        char *length_text = strchr(substring, ':');
        if (length_text)
            *length_text++ = 0;
        char *current = parameter_lookup(expression);
        char *result = parameter_substring(current, substring, length_text);
        free(current);
        return result;
    }
    char *modifier = NULL;
    int modifier_length = 0;
    int prefix = 0, longest = 0;
    for (size_t i = 1; expression[i]; i++) {
        if (expression[i] == '^' || expression[i] == ',') {
            char operation = expression[i];
            int all = expression[i+1] == operation;
            char *pattern = expression + i + (all ? 2 : 1);
            expression[i] = 0;
            char *current = parameter_lookup(expression);
            expression[i] = operation;
            char *result = parameter_case_convert(current, pattern, operation == '^', all);
            free(current);
            return result;
        }
    }
    for (size_t i = 1; expression[i]; i++) {
        if (expression[i] == '#' || expression[i] == '%') {
            modifier = expression + i;
            modifier_length = modifier[1] == expression[i] ? 2 : 1;
            prefix = expression[i] == '#';
            longest = modifier_length == 2;
            break;
        }
        if (expression[i] == '/') {
            modifier = expression + i;
            break;
        }
    }
    if (modifier) {
        char saved = *modifier;
        *modifier = 0;
        char *current = parameter_lookup(expression);
        *modifier = saved;
        if (saved == '#' || saved == '%') {
            char *pattern = modifier + modifier_length;
            char *result = parameter_remove_pattern(current, pattern, prefix, longest);
            free(current);
            return result;
        }
        int global = modifier[1] == '/';
        char *pattern = modifier + (global ? 2 : 1);
        char *replacement = strchr(pattern, '/');
        if (replacement)
            *replacement++ = 0;
        else
            replacement = "";
        char *result = parameter_replace_pattern(current, pattern, replacement, global);
        free(current);
        return result;
    }
    return parameter_lookup(expression);
}

static size_t parse_parameter(const char *s, size_t i, char **value)
{
    size_t p = i + 1;
    if (s[p] == '{') {
        size_t start = ++p;
        int depth = 1;
        int quote = 0;
        while (s[p] && depth) {
            if (s[p] == '\\' && s[p+1]) { p += 2; continue; }
            if (s[p] == '\'' && quote != '"') quote = quote == '\'' ? 0 : '\'';
            else if (s[p] == '"' && quote != '\'') quote = quote == '"' ? 0 : '"';
            else if (!quote && s[p] == '{') depth++;
            else if (!quote && s[p] == '}') depth--;
            if (depth) p++;
        }
        if (depth) {
            *value = xstrdup("$");
            return i + 1;
        }
        char *expression = strndup(s + start, p - start);
        *value = parameter_braced_value(expression);
        free(expression);
        return p + 1;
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
        if (s[p] == '[') {
            size_t end = p;
            while (s[end] && s[end] != ']') end++;
            if (s[end] == ']') {
                char *expression = strndup(s + start, end - start + 1);
                char *array_value = array_parameter_value(expression);
                *value = array_value ? array_value : xstrdup("");
                free(expression);
                return end + 1;
            }
        }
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
    if (*p->s == '$') {
        p->s++;
        char name[256];
        size_t n = 0;
        if (isdigit((unsigned char)*p->s)) {
            name[n++] = *p->s++;
        } else if (is_var_start(*p->s)) {
            while ((isalnum((unsigned char)*p->s) || *p->s == '_') && n + 1 < sizeof(name))
                name[n++] = *p->s++;
        } else {
            p->error = 1;
            return 0;
        }
        name[n] = 0;
        char *value = parameter_value(name);
        long long result = strtoll(value, NULL, 0);
        free(value);
        return result;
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

static long long arith_shift(ArithParser *p)
{
    long long value = arith_expr(p);
    for (;;) {
        arith_space(p);
        if (!strncmp(p->s, "<<", 2)) {
            p->s += 2;
            long long right = arith_expr(p);
            if (right < 0 || right >= 63) { p->error = 1; return 0; }
            value <<= right;
        } else if (!strncmp(p->s, ">>", 2)) {
            p->s += 2;
            long long right = arith_expr(p);
            if (right < 0 || right >= 63) { p->error = 1; return 0; }
            value >>= right;
        } else break;
    }
    return value;
}

static long long arith_compare(ArithParser *p)
{
    long long value = arith_shift(p);
    for (;;) {
        arith_space(p);
        if (!strncmp(p->s, "<=", 2)) { p->s += 2; value = value <= arith_shift(p); }
        else if (!strncmp(p->s, ">=", 2)) { p->s += 2; value = value >= arith_shift(p); }
        else if (*p->s == '<') { p->s++; value = value < arith_shift(p); }
        else if (*p->s == '>') { p->s++; value = value > arith_shift(p); }
        else break;
    }
    return value;
}

static long long arith_equality(ArithParser *p)
{
    long long value = arith_compare(p);
    for (;;) {
        arith_space(p);
        if (!strncmp(p->s, "==", 2)) { p->s += 2; value = value == arith_compare(p); }
        else if (!strncmp(p->s, "!=", 2)) { p->s += 2; value = value != arith_compare(p); }
        else break;
    }
    return value;
}

static long long arith_bitwise_and(ArithParser *p)
{
    long long value = arith_equality(p);
    for (;;) {
        arith_space(p);
        if (*p->s != '&' || p->s[1] == '&') break;
        p->s++;
        value &= arith_equality(p);
    }
    return value;
}

static long long arith_bitwise_xor(ArithParser *p)
{
    long long value = arith_bitwise_and(p);
    for (;;) {
        arith_space(p);
        if (*p->s != '^') break;
        p->s++;
        value ^= arith_bitwise_and(p);
    }
    return value;
}

static long long arith_bitwise_or(ArithParser *p)
{
    long long value = arith_bitwise_xor(p);
    for (;;) {
        arith_space(p);
        if (*p->s != '|' || p->s[1] == '|') break;
        p->s++;
        value |= arith_bitwise_xor(p);
    }
    return value;
}

static long long arith_logical_and(ArithParser *p)
{
    long long value = arith_bitwise_or(p);
    for (;;) {
        arith_space(p);
        if (strncmp(p->s, "&&", 2)) break;
        p->s += 2;
        long long right = arith_bitwise_or(p);
        value = value && right;
    }
    return value;
}

static long long arith_logical_or(ArithParser *p)
{
    long long value = arith_logical_and(p);
    for (;;) {
        arith_space(p);
        if (strncmp(p->s, "||", 2)) break;
        p->s += 2;
        long long right = arith_logical_and(p);
        value = value || right;
    }
    return value;
}

static long long arithmetic_value(const char *s, int *ok)
{
    char *expression = xstrdup(s);
    char *begin = expression;
    while (isspace((unsigned char)*begin)) begin++;
    char *end = begin + strlen(begin);
    while (end > begin && isspace((unsigned char)end[-1])) *--end = 0;
    int prefix_increment = 0, prefix_decrement = 0;
    if (!strncmp(begin, "++", 2)) { prefix_increment = 1; begin += 2; }
    else if (!strncmp(begin, "--", 2)) { prefix_decrement = 1; begin += 2; }
    size_t length = strlen(begin);
    int postfix_increment = length >= 2 && !strcmp(begin + length - 2, "++");
    int postfix_decrement = length >= 2 && !strcmp(begin + length - 2, "--");
    if (postfix_increment || postfix_decrement) begin[length - 2] = 0;
    char *assign = NULL;
    const char *assignment_op = NULL;
    static const char *operators[] = {"+=", "-=", "*=", "/=", "%=", "="};
    for (size_t i = 0; i < sizeof(operators)/sizeof(operators[0]); i++) {
        char *candidate = strstr(begin, operators[i]);
        if (candidate) {
            int valid = 1;
            if (!strcmp(operators[i], "=") &&
                ((candidate > begin && strchr("=!<>", candidate[-1])) || candidate[1] == '='))
                valid = 0;
            if (valid && (!assign || candidate < assign)) {
                assign = candidate;
                assignment_op = operators[i];
            }
        }
    }
    char variable[256] = "";
    int assignment = assign != NULL || prefix_increment || prefix_decrement || postfix_increment || postfix_decrement;
    char *rhs = begin;
    if (assignment) {
        char *variable_end = assign ? assign : begin + strlen(begin);
        while (variable_end > begin && isspace((unsigned char)variable_end[-1])) variable_end--;
        size_t n = (size_t)(variable_end - begin);
        if (n == 0 || n >= sizeof(variable)) { *ok = 0; free(expression); return 0; }
        memcpy(variable, begin, n);
        variable[n] = 0;
        if (!valid_identifier(variable) || readonly_contains(variable)) {
            if (readonly_contains(variable)) fprintf(stderr, "winksh: %s: readonly variable\n", variable);
            *ok = 0;
            free(expression);
            return 0;
        }
        if (assign) rhs = assign + strlen(assignment_op);
        else rhs = "0";
    }
    ArithParser parser = {.s = rhs, .error = 0};
    long long value = arith_logical_or(&parser);
    arith_space(&parser);
    if (*parser.s) parser.error = 1;
    if (assignment && !parser.error) {
        long long old = getenv(variable) ? strtoll(getenv(variable), NULL, 0) : 0;
        long long assigned = value;
        if (assign && strcmp(assignment_op, "=") != 0) {
            if (!strcmp(assignment_op, "+=")) assigned = old + value;
            else if (!strcmp(assignment_op, "-=")) assigned = old - value;
            else if (!strcmp(assignment_op, "*=")) assigned = old * value;
            else if (!strcmp(assignment_op, "/=")) { if (!value) parser.error = 1; else assigned = old / value; }
            else if (!strcmp(assignment_op, "%=")) { if (!value) parser.error = 1; else assigned = old % value; }
        } else if (prefix_increment || postfix_increment) assigned = old + 1;
        else if (prefix_decrement || postfix_decrement) assigned = old - 1;
        if (!parser.error) {
            char number[64];
            snprintf(number, sizeof(number), "%lld", assigned);
            if (setenv(variable, number, 1) < 0) parser.error = 1;
            if (postfix_increment || postfix_decrement) value = old;
            else value = assigned;
        }
    }
    *ok = !parser.error;
    free(expression);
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

static int expand_word_core(const char *raw, StringVec *fields)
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
        if (quote != '\'' && (c == '<' || c == '>') && raw[i+1] == '(') {
            size_t end = find_command_end(raw, i + 2);
            char *command = strndup(raw + i + 2, end - i - 2);
            char *path = process_substitution_path(command, c == '>');
            append_expansion(&b, fields, path, quote != 0);
            free(command);
            free(path);
            i = raw[end] == ')' ? end + 1 : end;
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

static int expand_word(const char *raw, StringVec *fields)
{
    StringVec alternatives = {0};
    if (brace_expand_recursive(raw, &alternatives, 0) < 0) {
        fprintf(stderr, "winksh: brace expansion: too many or invalid alternatives\n");
        vec_free(&alternatives);
        return 1;
    }
    for (size_t i = 0; i < alternatives.n; i++) {
        if (expand_word_core(alternatives.v[i], fields) < 0) {
            vec_free(&alternatives);
            return 1;
        }
    }
    vec_free(&alternatives);
    return 0;
}

static char *capture_command(const char *command)
{
    int fds[2];
    if (pipe(fds) < 0) return xstrdup("");
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) { close(fds[0]); close(fds[1]); return xstrdup(""); }
    if (pid == 0) {
        dup2(fds[1], STDOUT_FILENO);
        close(fds[0]);
        close(fds[1]);
        int status = execute_text(command);
        fflush(NULL);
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

static char *process_substitution_path(const char *command, int write_to_command)
{
    if (process_substitution_count >= MAX_PROCESS_SUBSTITUTIONS) {
        fprintf(stderr, "winksh: too many process substitutions\n");
        expansion_error = 1;
        return xstrdup("");
    }
    int descriptors[2];
    if (pipe(descriptors) < 0) {
        fprintf(stderr, "winksh: process substitution: %s\n", strerror(errno));
        expansion_error = 1;
        return xstrdup("");
    }
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        fprintf(stderr, "winksh: process substitution: %s\n", strerror(errno));
        close(descriptors[0]);
        close(descriptors[1]);
        expansion_error = 1;
        return xstrdup("");
    }
    if (pid == 0) {
        if (write_to_command) {
            dup2(descriptors[0], STDIN_FILENO);
        } else {
            dup2(descriptors[1], STDOUT_FILENO);
        }
        close(descriptors[0]);
        close(descriptors[1]);
        signal(SIGINT, SIG_DFL);
        signal(SIGQUIT, SIG_DFL);
        int status = execute_text(command);
        fflush(NULL);
        _exit(status & 255);
    }
    int retained = write_to_command ? descriptors[1] : descriptors[0];
    close(write_to_command ? descriptors[0] : descriptors[1]);
    process_substitutions[process_substitution_count].fd = retained;
    process_substitutions[process_substitution_count].pid = pid;
    process_substitution_count++;
    char path[64];
    if (access("/proc/self/fd", X_OK) == 0)
        snprintf(path, sizeof(path), "/proc/self/fd/%d", retained);
    else
        snprintf(path, sizeof(path), "/dev/fd/%d", retained);
    return xstrdup(path);
}

static void process_substitution_cleanup(void)
{
    for (size_t i = 0; i < process_substitution_count; i++) {
        if (process_substitutions[i].fd >= 0)
            close(process_substitutions[i].fd);
        process_substitutions[i].fd = -1;
    }
    for (size_t i = 0; i < process_substitution_count; i++) {
        int status = 0;
        while (waitpid(process_substitutions[i].pid, &status, 0) < 0 && errno == EINTR) {}
        process_substitutions[i].pid = -1;
    }
    process_substitution_count = 0;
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

static int run_function(size_t index, int argc, char **argv, int child_context)
{
    if (index >= function_count)
        return 127;
    char **saved_positional = positional;
    int saved_count = positional_count;
    int saved_return_pending = function_return_pending;
    int saved_return_status = function_return_status;
    EnvBackup *saved_local_backup = function_local_backup;
    positional_count = argc > 1 ? argc - 1 : 0;
    positional = positional_count ? calloc((size_t)positional_count + 1, sizeof(char *)) : NULL;
    if (positional_count && !positional) {
        positional = saved_positional;
        positional_count = saved_count;
        return 125;
    }
    for (int i = 0; i < positional_count; i++)
        positional[i] = xstrdup(argv[i + 1]);
    function_local_backup = NULL;
    function_return_pending = 0;
    function_return_status = 0;
    function_depth++;
    Ast *body = ast_clone(functions[index].body);
    int result = body ? run_ast(body, child_context) : 125;
    ast_free(body);
    if (function_return_pending)
        result = function_return_status;
    function_depth--;
    env_backup_restore(function_local_backup);
    function_local_backup = saved_local_backup;
    for (int i = 0; i < positional_count; i++)
        free(positional[i]);
    free(positional);
    positional = saved_positional;
    positional_count = saved_count;
    function_return_pending = saved_return_pending;
    function_return_status = saved_return_status;
    return result;
}

static void command_hash_clear(void)
{
    for (size_t i = 0; i < command_hash_count; i++) {
        free(command_hash[i].name);
        free(command_hash[i].path);
        command_hash[i].name = NULL;
        command_hash[i].path = NULL;
    }
    command_hash_count = 0;
    command_hash_next = 0;
}

static void command_hash_sync_path(void)
{
    const char *path = getenv("PATH");
    if (!path)
        path = "/bin:/sbin:/usr/bin:/usr/sbin";
    if (!command_hash_path || strcmp(command_hash_path, path)) {
        command_hash_clear();
        free(command_hash_path);
        command_hash_path = xstrdup(path);
    }
}

static int command_hash_find(const char *name)
{
    for (size_t i = 0; i < command_hash_count; i++)
        if (!strcmp(command_hash[i].name, name))
            return (int)i;
    return -1;
}

static int command_hash_store(const char *name, const char *path)
{
    int index = command_hash_find(name);
    if (index < 0) {
        if (command_hash_count < MAX_COMMAND_HASH)
            index = (int)command_hash_count++;
        else {
            index = (int)command_hash_next++;
            if (command_hash_next >= MAX_COMMAND_HASH)
                command_hash_next = 0;
            free(command_hash[index].name);
            free(command_hash[index].path);
        }
    } else {
        free(command_hash[index].name);
        free(command_hash[index].path);
    }
    command_hash[index].name = xstrdup(name);
    command_hash[index].path = xstrdup(path);
    return 0;
}

static int path_search(const char *name, char *out, size_t outsz)
{
    if (!name || !*name || !out || outsz == 0)
        return 0;
    if (strchr(name, '/')) {
        if (access(name, X_OK) == 0) {
            snprintf(out, outsz, "%s", name);
            return 1;
        }
        return 0;
    }
    command_hash_sync_path();
    int cached = command_hash_find(name);
    if (cached >= 0) {
        if (access(command_hash[cached].path, X_OK) == 0) {
            snprintf(out, outsz, "%s", command_hash[cached].path);
            return 1;
        }
        free(command_hash[cached].name);
        free(command_hash[cached].path);
        memmove(&command_hash[cached], &command_hash[cached + 1],
                (command_hash_count - (size_t)cached - 1) * sizeof(command_hash[0]));
        command_hash_count--;
        command_hash[command_hash_count].name = NULL;
        command_hash[command_hash_count].path = NULL;
    }
    const char *path = command_hash_path ? command_hash_path : "/bin:/sbin:/usr/bin:/usr/sbin";
    const char *cursor = path;
    for (;;) {
        const char *separator = strchr(cursor, ':');
        size_t directory_length = separator ? (size_t)(separator - cursor) : strlen(cursor);
        const char *directory = cursor;
        char current[PATH_MAX];
        if (directory_length == 0) {
            directory = ".";
            directory_length = 1;
        }
        if (directory_length + strlen(name) + 2 <= sizeof(current)) {
            memcpy(current, directory, directory_length);
            current[directory_length] = '/';
            strcpy(current + directory_length + 1, name);
            if (access(current, X_OK) == 0) {
                char absolute[PATH_MAX];
                const char *resolved = current;
                if (current[0] != '/') {
                    char cwd[PATH_MAX];
                    if (getcwd(cwd, sizeof(cwd)) &&
                        snprintf(absolute, sizeof(absolute), "%s/%s", cwd, current) < (int)sizeof(absolute))
                        resolved = absolute;
                }
                if (snprintf(out, outsz, "%s", resolved) >= (int)outsz)
                    return 0;
                command_hash_store(name, resolved);
                return 1;
            }
        }
        if (!separator)
            break;
        cursor = separator + 1;
    }
    return 0;
}

static int builtin_hash(int argc, char **argv)
{
    command_hash_sync_path();
    if (argc == 1) {
        for (size_t i = 0; i < command_hash_count; i++)
            printf("%s=%s\n", command_hash[i].name, command_hash[i].path);
        return 0;
    }
    int result = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-r")) {
            command_hash_clear();
            continue;
        }
        if (!strcmp(argv[i], "-p")) {
            if (i + 2 >= argc) {
                fprintf(stderr, "winksh: hash: -p requires PATH and NAME\n");
                return 2;
            }
            if (access(argv[i+1], X_OK) != 0) {
                fprintf(stderr, "winksh: hash: %s: %s\n", argv[i+1], strerror(errno));
                result = 1;
            } else {
                command_hash_store(argv[i+2], argv[i+1]);
            }
            i += 2;
            continue;
        }
        if (!strcmp(argv[i], "-t")) {
            if (i + 1 >= argc) {
                fprintf(stderr, "winksh: hash: -t requires a command name\n");
                return 2;
            }
            for (i++; i < argc; i++) {
                char path[PATH_MAX];
                if (path_search(argv[i], path, sizeof(path)))
                    puts(path);
                else {
                    fprintf(stderr, "winksh: hash: %s: not found\n", argv[i]);
                    result = 1;
                }
            }
            return result;
        }
        char path[PATH_MAX];
        if (!path_search(argv[i], path, sizeof(path))) {
            fprintf(stderr, "winksh: hash: %s: not found\n", argv[i]);
            result = 1;
        }
    }
    return result;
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


static int condition_eval_range(char **words, size_t start, size_t end);

static int condition_term_eval(char **words, size_t start, size_t end)
{
    while (end > start && !strcmp(words[start], "(")) {
        int depth = 0;
        int matches = 0;
        for (size_t i = start; i < end; i++) {
            if (!strcmp(words[i], "(")) depth++;
            else if (!strcmp(words[i], ")") && --depth == 0) {
                matches = i == end - 1;
                break;
            }
        }
        if (!matches) break;
        start++;
        end--;
    }
    if (start >= end)
        return 1;
    if (end - start == 1) {
        char *args[3] = {"test", words[start], NULL};
        return builtin_test(2, args) == 0;
    }
    if (end - start == 2 && !strcmp(words[start], "!"))
        return !condition_term_eval(words, start + 1, end);
    if (end - start == 3 &&
        (!strcmp(words[start + 1], "==") || !strcmp(words[start + 1], "=")))
        return fnmatch(words[start + 2], words[start], 0) == 0;
    if (end - start == 3 && !strcmp(words[start + 1], "!="))
        return fnmatch(words[start + 2], words[start], 0) != 0;
    if (end - start == 3 && !strcmp(words[start + 1], "=~"))
        return strstr(words[start], words[start + 2]) != NULL;
    if (end - start == 3 &&
        (!strcmp(words[start + 1], "<") || !strcmp(words[start + 1], ">"))) {
        int comparison = strcmp(words[start], words[start + 2]);
        return !strcmp(words[start + 1], "<") ? comparison < 0 : comparison > 0;
    }
    char **args = calloc(end - start + 2, sizeof(char *));
    if (!args)
        return 0;
    args[0] = "test";
    for (size_t i = start; i < end; i++)
        args[i - start + 1] = words[i];
    int result = builtin_test((int)(end - start + 1), args) == 0;
    free(args);
    return result;
}

static int condition_eval_range(char **words, size_t start, size_t end)
{
    int depth = 0;
    for (size_t i = end; i > start; i--) {
        size_t position = i - 1;
        if (!strcmp(words[position], ")")) depth++;
        else if (!strcmp(words[position], "(")) depth--;
        else if (depth == 0 && !strcmp(words[position], "||"))
            return condition_eval_range(words, start, position) || condition_eval_range(words, position + 1, end);
    }
    depth = 0;
    for (size_t i = end; i > start; i--) {
        size_t position = i - 1;
        if (!strcmp(words[position], ")")) depth++;
        else if (!strcmp(words[position], "(")) depth--;
        else if (depth == 0 && !strcmp(words[position], "&&"))
            return condition_eval_range(words, start, position) && condition_eval_range(words, position + 1, end);
    }
    return condition_term_eval(words, start, end);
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

static int is_builtin(const char *s);

static const char *alias_lookup(const char *name)
{
    for (size_t i = 0; i < alias_count; i++)
        if (!strcmp(aliases[i].name, name))
            return aliases[i].value;
    return NULL;
}

static int alias_set(const char *name, const char *value)
{
    if (!valid_identifier(name)) {
        fprintf(stderr, "winksh: alias: invalid name: %s\n", name);
        return 1;
    }
    for (size_t i = 0; i < alias_count; i++) {
        if (!strcmp(aliases[i].name, name)) {
            char *replacement = xstrdup(value);
            free(aliases[i].value);
            aliases[i].value = replacement;
            return 0;
        }
    }
    if (alias_count >= MAX_ALIASES) {
        fprintf(stderr, "winksh: alias: alias table full\n");
        return 1;
    }
    aliases[alias_count].name = xstrdup(name);
    aliases[alias_count].value = xstrdup(value);
    alias_count++;
    return 0;
}

static int alias_remove(const char *name)
{
    for (size_t i = 0; i < alias_count; i++) {
        if (!strcmp(aliases[i].name, name)) {
            free(aliases[i].name);
            free(aliases[i].value);
            memmove(&aliases[i], &aliases[i+1], (alias_count - i - 1) * sizeof(aliases[0]));
            alias_count--;
            return 0;
        }
    }
    fprintf(stderr, "winksh: unalias: %s: not found\n", name);
    return 1;
}

static int readonly_contains(const char *name)
{
    for (size_t i = 0; i < readonly_count; i++)
        if (!strcmp(readonly_variables[i], name))
            return 1;
    return 0;
}

static int readonly_add(const char *name)
{
    if (!valid_identifier(name)) {
        fprintf(stderr, "winksh: readonly: invalid name: %s\n", name);
        return 1;
    }
    if (readonly_contains(name))
        return 0;
    if (readonly_count >= MAX_READONLY) {
        fprintf(stderr, "winksh: readonly: variable table full\n");
        return 1;
    }
    readonly_variables[readonly_count++] = xstrdup(name);
    return 0;
}

static char *shell_quote_argument(const char *value)
{
    size_t length = 3;
    for (const char *p = value; *p; p++)
        length += *p == '\'' ? 4 : 1;
    char *quoted = malloc(length + 1);
    if (!quoted)
        return NULL;
    size_t out = 0;
    quoted[out++] = '\'';
    for (const char *p = value; *p; p++) {
        if (*p == '\'') {
            memcpy(quoted + out, "'\\''", 4);
            out += 4;
        } else {
            quoted[out++] = *p;
        }
    }
    quoted[out++] = '\'';
    quoted[out] = 0;
    return quoted;
}

static int builtin_alias(int argc, char **argv)
{
    if (argc == 1 || (argc == 2 && !strcmp(argv[1], "-p"))) {
        for (size_t i = 0; i < alias_count; i++)
            printf("alias %s=%s\n", aliases[i].name, aliases[i].value);
        return 0;
    }
    int result = 0;
    for (int i = 1; i < argc; i++) {
        char *equal = strchr(argv[i], '=');
        if (equal) {
            char *name = strndup(argv[i], (size_t)(equal - argv[i]));
            if (!name)
                return 125;
            result |= alias_set(name, equal + 1);
            free(name);
        } else {
            const char *value = alias_lookup(argv[i]);
            if (value)
                printf("alias %s=%s\n", argv[i], value);
            else {
                fprintf(stderr, "winksh: alias: %s: not found\n", argv[i]);
                result = 1;
            }
        }
    }
    return result;
}

static int builtin_unalias(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "-a")) {
        for (size_t i = 0; i < alias_count; i++) {
            free(aliases[i].name);
            free(aliases[i].value);
        }
        alias_count = 0;
        return 0;
    }
    if (argc < 2) {
        fprintf(stderr, "usage: unalias name... | unalias -a\n");
        return 2;
    }
    int result = 0;
    for (int i = 1; i < argc; i++)
        result |= alias_remove(argv[i]);
    return result;
}

static int trap_signal_number(const char *name)
{
    if (!name || !*name)
        return -1;
    if (!strcmp(name, "0") || !strcasecmp(name, "EXIT"))
        return 0;
    if (!strncasecmp(name, "SIG", 3))
        name += 3;
    struct SignalName { const char *name; int number; };
    static const struct SignalName names[] = {
        {"HUP", SIGHUP}, {"INT", SIGINT}, {"QUIT", SIGQUIT},
        {"ILL", SIGILL}, {"TRAP", SIGTRAP}, {"ABRT", SIGABRT},
        {"BUS", SIGBUS}, {"FPE", SIGFPE}, {"KILL", SIGKILL},
        {"USR1", SIGUSR1}, {"SEGV", SIGSEGV}, {"USR2", SIGUSR2},
        {"PIPE", SIGPIPE}, {"ALRM", SIGALRM}, {"TERM", SIGTERM},
        {"CHLD", SIGCHLD}, {"CONT", SIGCONT}, {"STOP", SIGSTOP},
        {"TSTP", SIGTSTP}, {"TTIN", SIGTTIN}, {"TTOU", SIGTTOU},
#ifdef SIGURG
        {"URG", SIGURG},
#endif
#ifdef SIGXCPU
        {"XCPU", SIGXCPU},
#endif
#ifdef SIGXFSZ
        {"XFSZ", SIGXFSZ},
#endif
#ifdef SIGVTALRM
        {"VTALRM", SIGVTALRM},
#endif
#ifdef SIGPROF
        {"PROF", SIGPROF},
#endif
#ifdef SIGWINCH
        {"WINCH", SIGWINCH},
#endif
#ifdef SIGSYS
        {"SYS", SIGSYS},
#endif
        {NULL, -1}
    };
    for (size_t i = 0; names[i].name; i++)
        if (!strcasecmp(name, names[i].name))
            return names[i].number;
    char *end;
    long value = strtol(name, &end, 10);
    if (*name && !*end && value > 0 && value < NSIG)
        return (int)value;
    return -1;
}

static int builtin_trap(int argc, char **argv)
{
    if (argc == 1 || (argc == 2 && !strcmp(argv[1], "-p"))) {
        if (exit_trap_command)
            printf("trap -- '%s' EXIT\n", exit_trap_command);
        for (int sig = 1; sig < NSIG; sig++)
            if (signal_trap_commands[sig])
                printf("trap -- '%s' %d\n", signal_trap_commands[sig], sig);
        return 0;
    }
    if (argc < 3) {
        fprintf(stderr, "usage: trap [-] COMMAND SIGNAL...\n");
        return 2;
    }
    int reset = !strcmp(argv[1], "-");
    const char *command = reset ? NULL : argv[1];
    int result = 0;
    for (int i = 2; i < argc; i++) {
        int sig = trap_signal_number(argv[i]);
        if (sig < 0 || sig == SIGKILL || sig == SIGSTOP) {
            fprintf(stderr, "winksh: trap: invalid or uncatchable signal: %s\n", argv[i]);
            result = 1;
            continue;
        }
        if (sig == 0) {
            free(exit_trap_command);
            exit_trap_command = command ? xstrdup(command) : NULL;
            continue;
        }
        free(signal_trap_commands[sig]);
        signal_trap_commands[sig] = command ? xstrdup(command) : NULL;
        signal_trap_pending[sig] = 0;
        signal_trap_installed[sig] = command && *command;
        if (!command) {
            if (sig == SIGINT) {
                struct sigaction action;
                memset(&action, 0, sizeof(action));
                action.sa_handler = on_signal;
                sigemptyset(&action.sa_mask);
                sigaction(sig, &action, NULL);
            } else {
                signal(sig, SIG_DFL);
            }
        }
        else if (!*command)
            signal(sig, SIG_IGN);
        else {
            struct sigaction action;
            memset(&action, 0, sizeof(action));
            action.sa_handler = on_signal;
            sigemptyset(&action.sa_mask);
            if (sigaction(sig, &action, NULL) < 0) {
                fprintf(stderr, "winksh: trap: %s: %s\n", argv[i], strerror(errno));
                result = 1;
            }
        }
    }
    return result;
}

static int builtin_readonly(int argc, char **argv)
{
    if (argc == 1) {
        for (size_t i = 0; i < readonly_count; i++) {
            const char *value = getenv(readonly_variables[i]);
            printf("readonly %s=%s\n", readonly_variables[i], value ? value : "");
        }
        return 0;
    }
    int result = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-p")) {
            for (size_t j = 0; j < readonly_count; j++) {
                const char *value = getenv(readonly_variables[j]);
                printf("readonly %s=%s\n", readonly_variables[j], value ? value : "");
            }
            continue;
        }
        char *equal = strchr(argv[i], '=');
        if (equal) {
            char *name = strndup(argv[i], (size_t)(equal - argv[i]));
            if (!name)
                return 125;
            if (!valid_identifier(name)) {
                fprintf(stderr, "winksh: readonly: invalid name: %s\n", name);
                free(name);
                result = 1;
                continue;
            }
            if (readonly_contains(name)) {
                fprintf(stderr, "winksh: readonly: %s: is readonly\n", name);
                free(name);
                result = 1;
                continue;
            }
            if (setenv(name, equal + 1, 1) < 0)
                result = 1;
            else
                result |= readonly_add(name);
            free(name);
        } else {
            if (!valid_identifier(argv[i])) {
                fprintf(stderr, "winksh: readonly: invalid name: %s\n", argv[i]);
                result = 1;
            } else {
                result |= readonly_add(argv[i]);
            }
        }
    }
    return result;
}

static int builtin_help(int argc, char **argv)
{
    const char *topic = argc > 1 ? argv[1] : "";
    if (!*topic) {
        printf("WinkShell %s\n", VERSION);
        puts("\nShell built-ins:");
        puts("  : . [ alias unalias about bg break cd clear command continue dirs");
        puts("  echo eval exec exit export false fg getopts hash help history jobs kill local");
        puts("  logout mapfile passwd popd printf pushd random read readarray readonly return set shift");
        puts("  source test times trap true type ulimit umask uname unset wait whoami");
        puts("  which env hostname winkhelp declare typeset hash builtin");
        puts("  cd -L|-P [DIRECTORY], pwd -L|-P, set -e -u -f -x");
        puts("  set -o pipefail; set +o OPTION; command -p|-v|-V; hash -r|-t");
        puts("\nWinkLinuxC commands:");
        puts("  winklogo winkdoctor winkfont winktheme winkcalc winktime winkgames");
        puts("  tictactoe ttt pong winkversion winkhello fortune cowsay matrix colors");
        puts("  winkfetch [--logo PATH|none] [--no-color] [--help] [--version] (built-in).");
        puts("\nCommand syntax:");
        puts("  ;  &&  ||  |  &  ( list )");
        puts("  <  >  >>  2>  2>>  2>&1  &>  &>>  <<<  <<  <<-");
        puts("  process substitution: <(COMMAND) and >(COMMAND)");
        puts("  brace expansion: {one,two} and {1..5}");
        puts("\nShell scripting:");
        puts("  if / then / else / fi");
        puts("  for / in / do / done; select / in / do / done");
        puts("  [[ CONDITIONAL EXPRESSION ]]; (( ARITHMETIC EXPRESSION ))");
        puts("  { COMMANDS; } executes a command group in the current shell");
        puts("  while / do / done; until / do / done");
        puts("  case / in / ;; / esac");
        puts("  break; continue; return; source FILE; name () { COMMANDS; }");
        puts("\nExpansion:");
        puts("  $NAME ${NAME} ${NAME:-word} ${NAME:+word} ${NAME:=word} ${NAME:?word}");
        puts("  indexed arrays: NAME=(VALUES...), NAME[INDEX]=VALUE, ${NAME[INDEX]}");
        puts("  ${NAME[@]} / ${NAME[*]} expand the array; ${#NAME[@]} returns its size.");
        puts("  $? $$ $! $# $0-$9 $@ $* $(command) $((expression)) `command`");
        puts("  ~ expansion, quoting, escaping, field splitting and pathname globbing");
        puts("\nInteractive features:");
        puts("  Up/Down history, Left/Right editing, Home/End, Delete, Tab completion");
        puts("  Persistent history in ~/.winksh_history; foreground/background jobs");
        puts("\nUse 'help TOPIC' or 'help COMMAND' for details.");
        return 0;
    }
    if (!strcmp(topic, "select")) {
        puts("select NAME [in WORDS...]; do COMMANDS; done");
        puts("Displays a numbered menu, reads a selection from standard input, sets REPLY,");
        puts("and assigns the selected word to NAME. Use break to leave the menu loop.");
        puts("PS3 controls the prompt; the default is '#? '.");
        return 0;
    }
    if (!strcmp(topic, "syntax")) {
        puts("Lists use ';'. Conditional lists use '&&' and '||'. Pipelines use '|'.");
        puts("Append '&' to run a list in the background. Parentheses run a subshell.");
        puts("Redirections: < > >> 2> 2>> 2>&1 &> &>> <<< << <<-");
        puts("Here-documents: COMMAND <<WORD ... WORD; quoted WORD disables expansion.");
        puts("Process substitution: COMMAND <(COMMAND) and COMMAND >(COMMAND).");
        return 0;
    }
    if (!strcmp(topic, "expansion")) {
        puts("Parameters: $NAME, ${NAME}, $?, $$, $!, $#, $0-$9, $@ and $*.");
        puts("Default/alternate/assignment/error forms: ${NAME:-word}, ${NAME:+word},");
        puts("${NAME:=word}, ${NAME:?word}. Command substitution: $(command) or `command`.");
        puts("Arithmetic expansion: $((expression)). Tilde expansion and pathname globbing are supported.");
        return 0;
    }
    if (!strcmp(topic, "jobs")) {
        puts("jobs lists tracked background jobs. fg brings a job to the foreground.");
        puts("bg resumes a stopped job in the background. wait waits for a job or all jobs.");
        puts("Use %N to refer to a job number. kill sends a signal to a process ID.");
        return 0;
    }
    if (!strcmp(topic, "read")) {
        puts("read [-r] [-s] [-p PROMPT] [-d DELIM] [-n COUNT] [-N COUNT] [-t TIMEOUT] [-u FD] [-a ARRAY] [NAME ...]");
        puts("Reads input from a descriptor. With no NAME, stores the line in REPLY.");
        puts("With multiple names, fields are split using IFS and the last name receives the remainder.");
        puts("-r disables backslash escaping; -s hides terminal input; -p prints a prompt.");
        puts("-d sets the delimiter; -n and -N limit characters; -t sets a timeout; -u selects a descriptor.");
        puts("-a stores fields in an indexed array.");
        return 0;
    }
    if (!strcmp(topic, "mapfile") || !strcmp(topic, "readarray")) {
        puts("mapfile [-t] [-n COUNT] [-s COUNT] [-O ORIGIN] [-u FD] [-d DELIM] [ARRAY]");
        puts("Reads input lines into an indexed array. readarray is an alias.");
        puts("-t removes the delimiter; -n limits lines; -s skips lines; -O sets the starting index.");
        puts("-u selects an input descriptor; -d selects the delimiter.");
        return 0;
    }
    if (!strcmp(topic, "hash")) {
        puts("hash [NAME ...] resolves and caches command paths.");
        puts("hash -r clears the command hash; hash -t NAME prints resolved paths.");
        puts("hash -p PATH NAME installs an explicit path for a command name.");
        return 0;
    }
    if (!strcmp(topic, "command")) {
        puts("command [-p] NAME [ARG ...] runs NAME as an external command.");
        puts("command -v NAME ... prints command resolution; command -V describes it.");
        puts("command -p uses a default system PATH. Use -- before a name beginning with '-'.");
        return 0;
    }
    if (!strcmp(topic, "trap")) {
        puts("trap [COMMAND] SIGNAL...");
        puts("trap - SIGNAL... resets handlers. trap -p displays installed handlers.");
        puts("Use EXIT or 0 for a command run when the shell exits.");
        return 0;
    }
    if (!strcmp(topic, "printf")) {
        puts("printf FORMAT [ARG ...] formats and prints its arguments.");
        puts("Conversions include %s, %c, %d, %i, %u, %o, %x, %X and floating-point forms.");
        puts("%b interprets backslash escapes; %q prints a shell-quoted argument.");
        puts("The format is reused while arguments remain. Backslash escapes include \\n, \\t, \\xHH and octal values.");
        return 0;
    }
    if (!strcmp(topic, "history")) {
        puts("history [COUNT] lists recent commands.");
        puts("history -c clears; -d OFFSET deletes; -r reads; -w writes; -s ARG ... adds an entry.");
        puts("Interactive history is saved in ~/.winksh_history.");
        return 0;
    }
    if (!strcmp(topic, "cd")) {
        puts("cd [-L|-P] [DIRECTORY] changes the current directory.");
        puts("cd - returns to OLDPWD. The default mode is logical (-L).");
        puts("PWD and OLDPWD are updated after a successful directory change.");
        return 0;
    }
    if (!strcmp(topic, "pwd")) {
        puts("pwd [-L|-P] prints the current directory.");
        puts("-L prefers a valid logical PWD; -P prints the physical path.");
        return 0;
    }
    if (!strcmp(topic, "exec")) {
        puts("exec [COMMAND [ARG ...]] replaces the shell with COMMAND.");
        puts("With no command, redirections are applied to the current shell.");
        return 0;
    }
    if (!strcmp(topic, "alias")) {
        puts("alias [NAME=VALUE ...] defines or lists command aliases.");
        puts("unalias NAME... removes aliases; unalias -a removes all aliases.");
        return 0;
    }
    if (!strcmp(topic, "function") || !strcmp(topic, "local")) {
        puts("Define functions with name () { COMMANDS; } or function name { COMMANDS; }.");
        puts("Arguments are available as $1 through $9, with $@, $* and $#.");
        puts("local NAME[=VALUE] creates a variable restored when the function returns.");
        puts("return [STATUS] exits the current function.");
        return 0;
    }
    if (!strcmp(topic, "readonly")) {
        puts("readonly [NAME[=VALUE] ...] marks shell variables as read-only.");
        puts("Assignments and unset operations on read-only variables are rejected.");
        return 0;
    }
    if (is_builtin(topic)) {
        printf("%s is a WinkShell built-in. Run '%s --help' only if the command supports it.\n", topic, topic);
        return 0;
    }
    char path[PATH_MAX];
    if (path_search(topic, path, sizeof(path))) {
        printf("%s is an external command at %s.\n", topic, path);
        return 0;
    }
    fprintf(stderr, "help: no help topic for '%s'\n", topic);
    return 1;
}

static void run_pending_traps(void);

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

#define wf_DEFAULT_LOGO_PATH "/usr/share/winklinuxc/logo.txt"
#define wf_LOGO_LINE_COUNT 96
#define wf_LOGO_LINE_LENGTH 512
#define wf_INFO_COUNT 16
#define wf_INFO_VALUE_LENGTH 320
#define wf_COLOR_RESET "\033[0m"

struct wf_InfoLine {
    const char *label;
    char value[wf_INFO_VALUE_LENGTH];
};

static int wf_use_color = 1;
static char wf_logo_lines[wf_LOGO_LINE_COUNT][wf_LOGO_LINE_LENGTH];
static size_t wf_logo_count;
static size_t wf_logo_width;

static void wf_trim(char *text)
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

static int wf_read_first_line(const char *path, char *buffer, size_t size)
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
    wf_trim(buffer);
    return 0;
}

static int wf_read_number_kb(const char *key, unsigned long long *result)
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

static void wf_human_size(unsigned long long bytes, char *output, size_t size)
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

static size_t wf_visible_width(const char *text)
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

static void wf_remove_line_ending(char *line)
{
    size_t length = strlen(line);
    while (length > 0 && (line[length - 1] == '\n' || line[length - 1] == '\r')) {
        line[--length] = '\0';
    }
}

static int wf_load_logo(const char *path)
{
    FILE *file = fopen(path, "r");
    if (file == NULL) {
        fprintf(stderr, "winkfetch: cannot open logo file: %s\n", path);
        return -1;
    }

    wf_logo_count = 0;
    wf_logo_width = 0;

    while (wf_logo_count < wf_LOGO_LINE_COUNT && fgets(wf_logo_lines[wf_logo_count], wf_LOGO_LINE_LENGTH, file) != NULL) {
        wf_remove_line_ending(wf_logo_lines[wf_logo_count]);
        size_t width = wf_visible_width(wf_logo_lines[wf_logo_count]);
        if (width > wf_logo_width) {
            wf_logo_width = width;
        }
        wf_logo_count++;
    }

    fclose(file);
    return 0;
}

static void wf_set_info(struct wf_InfoLine *info, size_t index, const char *label, const char *value)
{
    if (index >= wf_INFO_COUNT) {
        return;
    }

    info[index].label = label;
    snprintf(info[index].value, sizeof(info[index].value), "%s", value != NULL && value[0] != '\0' ? value : "Unknown");
}

static void wf_get_os_name(char *output, size_t size)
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
            wf_trim(value);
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

static void wf_get_cpu_name(char *output, size_t size)
{
    FILE *file = fopen("/proc/cpuinfo", "r");
    if (file == NULL) {
        snprintf(output, size, "Unknown");
        return;
    }

    char line[512];
    output[0] = '\0';
    const char *keys[] = {"model name", "Hardware", "Processor", "Model"};

    while (fgets(line, sizeof(line), file) != NULL) {
        for (size_t i = 0; i < sizeof(keys) / sizeof(keys[0]); i++) {
            size_t length = strlen(keys[i]);
            if (strncmp(line, keys[i], length) == 0) {
                char *colon = strchr(line, ':');
                if (colon != NULL) {
                    snprintf(output, size, "%s", colon + 1);
                    wf_trim(output);
                    fclose(file);
                    return;
                }
            }
        }
    }

    fclose(file);
    snprintf(output, size, "Unknown");
}

static void wf_get_host_name(char *output, size_t size)
{
    if (wf_read_first_line("/sys/devices/virtual/dmi/id/product_name", output, size) == 0 && output[0] != '\0') {
        return;
    }

    if (gethostname(output, size) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    output[size - 1] = '\0';
}

static void wf_get_uptime(char *output, size_t size)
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

static unsigned long count_packages(void)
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

static void wf_get_memory(char *output, size_t size)
{
    unsigned long long total = 0;
    unsigned long long available = 0;

    if (wf_read_number_kb("MemTotal:", &total) != 0 || wf_read_number_kb("MemAvailable:", &available) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    unsigned long long total_bytes = total * 1024ULL;
    unsigned long long used_bytes = total > available ? (total - available) * 1024ULL : 0;
    char used[48];
    char full[48];
    wf_human_size(used_bytes, used, sizeof(used));
    wf_human_size(total_bytes, full, sizeof(full));
    snprintf(output, size, "%s / %s", used, full);
}

static void wf_get_swap(char *output, size_t size)
{
    unsigned long long total = 0;
    unsigned long long free_space = 0;

    if (wf_read_number_kb("SwapTotal:", &total) != 0 || wf_read_number_kb("SwapFree:", &free_space) != 0) {
        snprintf(output, size, "Unknown");
        return;
    }

    char used[48];
    char full[48];
    wf_human_size((total > free_space ? total - free_space : 0) * 1024ULL, used, sizeof(used));
    wf_human_size(total * 1024ULL, full, sizeof(full));
    snprintf(output, size, "%s / %s", used, full);
}

static void wf_get_disk(char *output, size_t size)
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
    wf_human_size(used, used_text, sizeof(used_text));
    wf_human_size(total, total_text, sizeof(total_text));
    snprintf(output, size, "%s / %s", used_text, total_text);
}

static void wf_get_local_ip(char *output, size_t size)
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

static void wf_get_gpu(char *output, size_t size)
{
    DIR *directory = opendir("/sys/class/drm");
    if (directory == NULL) {
        snprintf(output, size, "Not detected");
        return;
    }

    struct dirent *entry;
    output[0] = '\0';

    while ((entry = readdir(directory)) != NULL) {
        if (strncmp(entry->d_name, "card", 4) != 0 || entry->d_name[4] < '0' || entry->d_name[4] > '9') {
            continue;
        }

        char path[PATH_MAX];
        char vendor[32];
        snprintf(path, sizeof(path), "/sys/class/drm/%s/device/vendor", entry->d_name);
        if (wf_read_first_line(path, vendor, sizeof(vendor)) != 0) {
            continue;
        }

        if (strcmp(vendor, "0x10de") == 0) {
            snprintf(output, size, "NVIDIA graphics");
        } else if (strcmp(vendor, "0x1002") == 0) {
            snprintf(output, size, "AMD graphics");
        } else if (strcmp(vendor, "0x8086") == 0) {
            snprintf(output, size, "Intel graphics");
        } else if (strcmp(vendor, "0x1af4") == 0 || strcmp(vendor, "0x1234") == 0) {
            snprintf(output, size, "Virtual graphics adapter");
        } else {
            snprintf(output, size, "PCI graphics device (%s)", vendor);
        }
        break;
    }

    closedir(directory);
    if (output[0] == '\0') {
        snprintf(output, size, "Not detected");
    }
}

static void wf_collect_info(struct wf_InfoLine *info)
{
    struct utsname system;
    char buffer[wf_INFO_VALUE_LENGTH];
    char os[wf_INFO_VALUE_LENGTH];
    char host[wf_INFO_VALUE_LENGTH];
    char cpu[wf_INFO_VALUE_LENGTH];
    char version[wf_INFO_VALUE_LENGTH];
    char locale[wf_INFO_VALUE_LENGTH];
    char session[wf_INFO_VALUE_LENGTH];
    unsigned long packages = count_packages();
    size_t index = 0;

    wf_get_os_name(os, sizeof(os));
    wf_get_host_name(host, sizeof(host));
    wf_get_cpu_name(cpu, sizeof(cpu));
    wf_get_uptime(buffer, sizeof(buffer));
    wf_set_info(info, index++, "system", os);
    wf_set_info(info, index++, "host", host);

    if (uname(&system) == 0) {
        snprintf(version, sizeof(version), "%s (%s)", system.release, system.machine);
        wf_set_info(info, index++, "kernel", version);
        wf_set_info(info, index++, "architecture", system.machine);
    } else {
        wf_set_info(info, index++, "kernel", "Unknown");
        wf_set_info(info, index++, "architecture", "Unknown");
    }

    wf_set_info(info, index++, "uptime", buffer);
    if (packages > 0) {
        snprintf(buffer, sizeof(buffer), "%lu installed", packages);
    } else {
        snprintf(buffer, sizeof(buffer), "Not available");
    }
    wf_set_info(info, index++, "packages", buffer);

    const char *shell = getenv("SHELL");
    wf_set_info(info, index++, "shell", shell != NULL ? shell : "Unknown");

    const char *desktop = getenv("XDG_CURRENT_DESKTOP");
    const char *session_type = getenv("XDG_SESSION_TYPE");
    if (desktop != NULL && desktop[0] != '\0') {
        if (session_type != NULL && session_type[0] != '\0') {
            snprintf(session, sizeof(session), "%s (%s)", desktop, session_type);
        } else {
            snprintf(session, sizeof(session), "%s", desktop);
        }
    } else if (session_type != NULL && session_type[0] != '\0') {
        snprintf(session, sizeof(session), "%s", session_type);
    } else {
        snprintf(session, sizeof(session), "Console");
    }
    wf_set_info(info, index++, "session", session);

    const char *terminal = getenv("TERM");
    wf_set_info(info, index++, "terminal", terminal != NULL ? terminal : "Console");
    wf_set_info(info, index++, "processor", cpu);

    wf_get_gpu(buffer, sizeof(buffer));
    wf_set_info(info, index++, "graphics", buffer);

    wf_get_memory(buffer, sizeof(buffer));
    wf_set_info(info, index++, "memory", buffer);
    wf_get_swap(buffer, sizeof(buffer));
    wf_set_info(info, index++, "swap", buffer);
    wf_get_disk(buffer, sizeof(buffer));
    wf_set_info(info, index++, "root disk", buffer);
    wf_get_local_ip(buffer, sizeof(buffer));
    wf_set_info(info, index++, "network", buffer);

    const char *locale_env = getenv("LC_ALL");
    if (locale_env == NULL || locale_env[0] == '\0') {
        locale_env = getenv("LANG");
    }
    snprintf(locale, sizeof(locale), "%s", locale_env != NULL && locale_env[0] != '\0' ? locale_env : "Unknown");
    wf_set_info(info, index++, "locale", locale);
}

static void wf_print_padding(size_t count)
{
    for (size_t i = 0; i < count; i++) {
        putchar(' ');
    }
}

static void wf_print_palette(void)
{
    static const int palette[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};

    if (wf_use_color) {
        printf("\033[38;5;141mcolors\033[0m  ");
        for (size_t i = 0; i < sizeof(palette) / sizeof(palette[0]); i++) {
            printf("\033[48;5;%dm  \033[0m", palette[i]);
        }
    } else {
        printf("colors  0 1 2 3 4 5 6 7 8 9 A B C D E F");
    }
    putchar('\n');
}

static void wf_print_output(const struct wf_InfoLine *info)
{
    const size_t column = wf_logo_width > 0 ? wf_logo_width + 4 : 0;
    const char *title_color = "\033[38;5;213m";
    const char *label_color = "\033[38;5;141m";
    const char *value_color = "\033[38;5;252m";
    const char *accent_color = "\033[38;5;117m";

    size_t rows = wf_logo_count;
    if (rows < wf_INFO_COUNT + 3) {
        rows = wf_INFO_COUNT + 3;
    }

    for (size_t row = 0; row < rows; row++) {
        const char *logo_line = row < wf_logo_count ? wf_logo_lines[row] : "";
        size_t line_width = wf_visible_width(logo_line);

        if (logo_line[0] != '\0') {
            if (wf_use_color) {
                fputs(row < 14 ? "\033[38;5;245m" : "\033[38;5;141m", stdout);
                fputs(logo_line, stdout);
                fputs(wf_COLOR_RESET, stdout);
            } else {
                fputs(logo_line, stdout);
            }
        }
        if (line_width < column) {
            wf_print_padding(column - line_width);
        } else if (column == 0 && line_width > 0) {
            putchar(' ');
        }

        if (row == 0) {
            if (wf_use_color) {
                printf("%sWINKLINUXC%s  %sSYSTEM SNAPSHOT%s", title_color, wf_COLOR_RESET, accent_color, wf_COLOR_RESET);
            } else {
                printf("WINKLINUXC  SYSTEM SNAPSHOT");
            }
        } else if (row == 1) {
            if (wf_use_color) {
                printf("%s────────────────────────────────%s", accent_color, wf_COLOR_RESET);
            } else {
                printf("--------------------------------");
            }
        } else if (row < wf_INFO_COUNT + 2) {
            size_t item = row - 2;
            if (wf_use_color) {
                printf("%s%-12s%s %s%s%s", label_color, info[item].label, wf_COLOR_RESET, value_color, info[item].value, wf_COLOR_RESET);
            } else {
                printf("%-12s %s", info[item].label, info[item].value);
            }
        } else if (row == wf_INFO_COUNT + 2) {
            wf_print_palette();
            continue;
        }

        putchar('\n');
    }
}

static void wf_print_help(const char *program)
{
    printf("Usage: %s [options]\n", program);
    printf("  --logo PATH   use a logo file instead of the built-in WinkLinuxC path\n");
    printf("  --logo none   print system information without a logo\n");
    printf("  --no-color    disable ANSI colors\n");
    printf("  --help        show this help\n");
    printf("  --version     show the winkfetch version\n");
}

static int winkfetch_builtin(int argc, char **argv)
{
    const char *logo_path = wf_DEFAULT_LOGO_PATH;
    int show_logo = 1;
    wf_use_color = 1;
    wf_logo_count = 0;
    wf_logo_width = 0;

    if (!isatty(STDOUT_FILENO) || getenv("NO_COLOR") != NULL) {
        wf_use_color = 0;
    }

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-color") == 0) {
            wf_use_color = 0;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            wf_print_help(argv[0]);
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
            wf_print_help(argv[0]);
            return 2;
        }
    }

    if (show_logo && wf_load_logo(logo_path) != 0) {
        return 1;
    }

    struct wf_InfoLine info[wf_INFO_COUNT];
    memset(info, 0, sizeof(info));
    wf_collect_info(info);
    wf_print_output(info);
    return 0;
}

static int is_builtin(const char *s)
{
    static const char *names[] = {
        ":",".","[","about","alias","bg","break","builtin","cd","clear","command","continue","cowsay","declare","dirs","echo","eval","exec","exit","export","false","fg","fortune","help","history","jobs","kill","local","logout","matrix","passwd","printf","pwd","pushd","popd","read","readonly","return","set","shift","source","test","trap","type","typeset","umask","uname","unalias","unset","wait","whoami","which","true","random","colors","hostname","env","winklogo","winkdoctor","winkfont","winktheme","winkcalc","winktime","winkgames","winkfetch","tictactoe","ttt","pong","winkversion","winkhelp","winkabout","winkhello","getopts","hash","mapfile","readarray","times","ulimit",NULL
    };
    for (int i = 0; names[i]; i++) if (!strcmp(s, names[i])) return 1;
    return 0;
}

static int shell_option_set(const char *name, int enabled)
{
    int *option = NULL;
    if (!strcmp(name, "errexit") || !strcmp(name, "-e")) option = &shell_errexit;
    else if (!strcmp(name, "nounset") || !strcmp(name, "-u")) option = &shell_nounset;
    else if (!strcmp(name, "noglob") || !strcmp(name, "-f")) option = &shell_noglob;
    else if (!strcmp(name, "xtrace") || !strcmp(name, "-x")) option = &shell_xtrace;
    else if (!strcmp(name, "pipefail")) option = &shell_pipefail;
    else return -1;
    *option = enabled;
    return 0;
}

static void shell_options_print(void)
{
    printf("errexit        %s\n", shell_errexit ? "on" : "off");
    printf("nounset        %s\n", shell_nounset ? "on" : "off");
    printf("noglob         %s\n", shell_noglob ? "on" : "off");
    printf("xtrace         %s\n", shell_xtrace ? "on" : "off");
    printf("pipefail       %s\n", shell_pipefail ? "on" : "off");
}

static int builtin_set(int argc, char **argv)
{
    if (argc == 1) {
        extern char **environ;
        for (char **entry = environ; *entry; entry++) puts(*entry);
        return 0;
    }
    if (!strcmp(argv[1], "--")) {
        for (int i = 0; i < positional_count; i++) free(positional[i]);
        free(positional);
        positional_count = argc - 2;
        positional = calloc((size_t)positional_count + 1, sizeof(char *));
        if (!positional) return 125;
        for (int i = 0; i < positional_count; i++) positional[i] = xstrdup(argv[i+2]);
        return 0;
    }
    if ((!strcmp(argv[1], "-o") || !strcmp(argv[1], "+o")) && argc == 2) {
        shell_options_print();
        return 0;
    }
    if ((!strcmp(argv[1], "-o") || !strcmp(argv[1], "+o")) && argc >= 3) {
        int enabled = argv[1][0] == '-';
        int result = 0;
        for (int i = 2; i < argc; i++) {
            if (shell_option_set(argv[i], enabled) < 0) {
                fprintf(stderr, "winksh: set: invalid option name: %s\n", argv[i]);
                result = 2;
            }
        }
        return result;
    }
    if ((argv[1][0] == '-' || argv[1][0] == '+') && argv[1][1]) {
        int enabled = argv[1][0] == '-';
        for (size_t i = 1; argv[1][i]; i++) {
            char option[3] = {'-', argv[1][i], 0};
            if (shell_option_set(option, enabled) < 0) {
                fprintf(stderr, "winksh: set: invalid option -- %c\n", argv[1][i]);
                return 2;
            }
        }
        return 0;
    }
    extern char **environ;
    for (char **entry = environ; *entry; entry++) puts(*entry);
    return 0;
}

static int read_wait_ready(int fd, double timeout)
{
    if (fd < 0 || fd >= FD_SETSIZE) {
        errno = EINVAL;
        return -1;
    }
    for (;;) {
        fd_set readers;
        FD_ZERO(&readers);
        FD_SET(fd, &readers);
        struct timeval value;
        struct timeval *pointer = NULL;
        if (timeout >= 0) {
            if (timeout > 2147483.0)
                timeout = 2147483.0;
            value.tv_sec = (time_t)timeout;
            value.tv_usec = (suseconds_t)((timeout - (double)value.tv_sec) * 1000000.0);
            if (value.tv_usec < 0) value.tv_usec = 0;
            pointer = &value;
        }
        int result = select(fd + 1, &readers, NULL, NULL, pointer);
        if (result < 0 && errno == EINTR && !interrupted)
            continue;
        return result;
    }
}

static double read_monotonic_seconds(void)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) < 0)
        return 0.0;
    return (double)now.tv_sec + (double)now.tv_nsec / 1000000000.0;
}

static int read_ifs_whitespace(unsigned char character, const char *ifs)
{
    return (character == ' ' || character == '\t' || character == '\n') &&
           strchr(ifs, character) != NULL;
}

static size_t read_skip_leading_ifs_whitespace(const char *line, size_t length,
                                                size_t position, const char *ifs)
{
    while (position < length && read_ifs_whitespace((unsigned char)line[position], ifs))
        position++;
    return position;
}

static size_t read_consume_ifs_separator(const char *line, size_t length,
                                         size_t position, const char *ifs)
{
    if (position >= length || !strchr(ifs, line[position]))
        return position;
    if (read_ifs_whitespace((unsigned char)line[position], ifs)) {
        while (position < length && read_ifs_whitespace((unsigned char)line[position], ifs))
            position++;
        if (position < length && strchr(ifs, line[position]) &&
            !read_ifs_whitespace((unsigned char)line[position], ifs)) {
            position++;
            while (position < length && read_ifs_whitespace((unsigned char)line[position], ifs))
                position++;
        }
    } else {
        position++;
        while (position < length && read_ifs_whitespace((unsigned char)line[position], ifs))
            position++;
    }
    return position;
}

static void read_split_fields(const char *line, const char *ifs, StringVec *fields)
{
    if (!ifs || !*ifs) {
        vec_push(fields, line);
        return;
    }
    size_t length = strlen(line);
    size_t position = read_skip_leading_ifs_whitespace(line, length, 0, ifs);
    while (position < length) {
        size_t start = position;
        while (position < length && !strchr(ifs, line[position]))
            position++;
        char *field = strndup(line + start, position - start);
        vec_push(fields, field);
        free(field);
        if (position >= length)
            break;
        position = read_consume_ifs_separator(line, length, position, ifs);
    }
}

static char *read_single_value(const char *line, const char *ifs)
{
    if (!ifs || !*ifs)
        return xstrdup(line);
    size_t length = strlen(line);
    size_t start = read_skip_leading_ifs_whitespace(line, length, 0, ifs);
    while (length > start && read_ifs_whitespace((unsigned char)line[length - 1], ifs))
        length--;
    return strndup(line + start, length - start);
}

static void read_assign_values(const char *line, const char *ifs,
                               int name_count, char **names, int *result)
{
    size_t length = strlen(line);
    size_t position = 0;
    for (int i = 0; i < name_count; i++) {
        char *value = NULL;
        if (i == name_count - 1) {
            position = read_skip_leading_ifs_whitespace(line, length, position, ifs);
            size_t end = length;
            while (end > position && read_ifs_whitespace((unsigned char)line[end - 1], ifs))
                end--;
            value = strndup(line + position, end - position);
        } else {
            position = read_skip_leading_ifs_whitespace(line, length, position, ifs);
            size_t start = position;
            while (position < length && !strchr(ifs, line[position]))
                position++;
            value = strndup(line + start, position - start);
            if (position < length)
                position = read_consume_ifs_separator(line, length, position, ifs);
        }
        if (!value) {
            *result = 125;
            return;
        }
        if (setenv(names[i], value, 1) < 0) {
            fprintf(stderr, "winksh: read: %s: %s\n", names[i], strerror(errno));
            *result = 1;
        }
        free(value);
    }
}

static int builtin_read(int argc, char **argv)
{
    int raw = 0;
    int silent = 0;
    int exact = 0;
    long character_limit = 0;
    int character_limit_set = 0;
    int array_mode = 0;
    int input_fd = STDIN_FILENO;
    int delimiter = '\n';
    double timeout = -1.0;
    const char *prompt = NULL;
    int index = 1;
    while (index < argc && argv[index][0] == '-') {
        if (!strcmp(argv[index], "--")) {
            index++;
            break;
        }
        if (!strcmp(argv[index], "-p") || !strcmp(argv[index], "-d") ||
            !strcmp(argv[index], "-n") || !strcmp(argv[index], "-N") ||
            !strcmp(argv[index], "-t") || !strcmp(argv[index], "-u") ||
            !strcmp(argv[index], "-a")) {
            const char *option = argv[index++];
            if (index >= argc) {
                fprintf(stderr, "winksh: read: %s requires an argument\n", option);
                return 2;
            }
            const char *argument = argv[index++];
            char *end = NULL;
            errno = 0;
            if (!strcmp(option, "-p")) {
                prompt = argument;
            } else if (!strcmp(option, "-d")) {
                delimiter = argument[0] ? (unsigned char)argument[0] : 0;
            } else if (!strcmp(option, "-n") || !strcmp(option, "-N")) {
                long parsed = strtol(argument, &end, 10);
                if (errno || !end || *end || parsed < 0 || parsed > MAX_LINE) {
                    fprintf(stderr, "winksh: read: invalid character count: %s\n", argument);
                    return 2;
                }
                character_limit = parsed;
                character_limit_set = 1;
                exact = !strcmp(option, "-N");
            } else if (!strcmp(option, "-t")) {
                timeout = strtod(argument, &end);
                if (errno || !end || *end || timeout < 0) {
                    fprintf(stderr, "winksh: read: invalid timeout: %s\n", argument);
                    return 2;
                }
            } else if (!strcmp(option, "-u")) {
                long descriptor = strtol(argument, &end, 10);
                if (errno || !end || *end || descriptor < 0 || descriptor > INT_MAX) {
                    fprintf(stderr, "winksh: read: invalid descriptor: %s\n", argument);
                    return 2;
                }
                input_fd = (int)descriptor;
            } else {
                array_mode = 1;
                if (!valid_identifier(argument)) {
                    fprintf(stderr, "winksh: read: invalid array name: %s\n", argument);
                    return 2;
                }
                if (readonly_contains(argument)) {
                    fprintf(stderr, "winksh: read: %s: readonly variable\n", argument);
                    return 1;
                }
                if (index < argc && argv[index][0] != '-') {
                    fprintf(stderr, "winksh: read: -a accepts one array name\n");
                    return 2;
                }
            }
            continue;
        }
        if (argv[index][1] && argv[index][1] != '-') {
            for (size_t flag = 1; argv[index][flag]; flag++) {
                if (argv[index][flag] == 'r') raw = 1;
                else if (argv[index][flag] == 's') silent = 1;
                else {
                    fprintf(stderr, "winksh: read: invalid option: -%c\n", argv[index][flag]);
                    return 2;
                }
            }
            index++;
            continue;
        }
        fprintf(stderr, "winksh: read: invalid option: %s\n", argv[index]);
        return 2;
    }
    int name_count = argc - index;
    if (array_mode && name_count != 0) {
        fprintf(stderr, "winksh: read: too many variable names with -a\n");
        return 2;
    }
    if (!array_mode && name_count == 0)
        name_count = 1;
    for (int i = 0; i < name_count; i++) {
        const char *name = argc - index > 0 ? argv[index + i] : "REPLY";
        if (!valid_identifier(name)) {
            fprintf(stderr, "winksh: read: invalid variable name: %s\n", name);
            return 2;
        }
        if (readonly_contains(name)) {
            fprintf(stderr, "winksh: read: %s: readonly variable\n", name);
            return 1;
        }
    }
    if (prompt && isatty(input_fd)) {
        fputs(prompt, stdout);
        fflush(stdout);
    }
    struct termios old_terminal;
    int restore_terminal = 0;
    if (silent && isatty(input_fd) && tcgetattr(input_fd, &old_terminal) == 0) {
        struct termios no_echo = old_terminal;
        no_echo.c_lflag &= (tcflag_t)~ECHO;
        if (tcsetattr(input_fd, TCSAFLUSH, &no_echo) == 0)
            restore_terminal = 1;
    }
    char *line = NULL;
    size_t capacity = 128;
    size_t length = 0;
    line = calloc(capacity, 1);
    if (!line) {
        if (restore_terminal) tcsetattr(input_fd, TCSAFLUSH, &old_terminal);
        return 125;
    }
    int result = 0;
    int ended_by_delimiter = 0;
    double deadline = timeout >= 0 ? read_monotonic_seconds() + timeout : -1.0;
    while (!character_limit_set || (long)length < character_limit) {
        double remaining = deadline < 0 ? -1.0 : deadline - read_monotonic_seconds();
        if (deadline >= 0 && remaining < 0) {
            result = 1;
            break;
        }
        int ready = read_wait_ready(input_fd, remaining);
        if (ready <= 0) {
            result = 1;
            break;
        }
        unsigned char character;
        ssize_t received = read(input_fd, &character, 1);
        if (received < 0 && errno == EINTR)
            continue;
        if (received <= 0) {
            result = 1;
            break;
        }
        if (!exact && character == (unsigned char)delimiter) {
            ended_by_delimiter = 1;
            break;
        }
        if (length + 2 > capacity) {
            capacity *= 2;
            line = xrealloc(line, capacity);
        }
        line[length++] = (char)character;
        line[length] = 0;
        if (character_limit && !exact && (long)length >= character_limit)
            break;
    }
    if (restore_terminal) {
        tcsetattr(input_fd, TCSAFLUSH, &old_terminal);
        if (isatty(STDOUT_FILENO)) putchar('\n');
    }
    if (exact && character_limit && (long)length < character_limit)
        result = 1;
    if (!character_limit_set && !ended_by_delimiter && result == 0)
        result = 1;
    if (!raw) {
        size_t read_position = 0;
        size_t write_position = 0;
        while (line[read_position]) {
            if (line[read_position] == '\\' && line[read_position + 1])
                read_position++;
            line[write_position++] = line[read_position++];
        }
        line[write_position] = 0;
    }
    const char *ifs = getenv("IFS");
    if (!ifs) ifs = " \t\n";
    StringVec fields = {0};
    if (array_mode) {
        read_split_fields(line, ifs, &fields);
        result |= array_replace(argv[index - 1], &fields);
    } else if (name_count == 1) {
        const char *name = argc - index > 0 ? argv[index] : "REPLY";
        char *value = read_single_value(line, ifs);
        if (setenv(name, value, 1) < 0) {
            fprintf(stderr, "winksh: read: %s: %s\n", name, strerror(errno));
            result = 1;
        }
        free(value);
    } else {
        char **names = calloc((size_t)name_count, sizeof(char *));
        if (!names) {
            result = 125;
        } else {
            for (int i = 0; i < name_count; i++) names[i] = argv[index + i];
            read_assign_values(line, ifs, name_count, names, &result);
            free(names);
        }
    }
    vec_free(&fields);
    free(line);
    return result;
}

static int builtin_local(int argc, char **argv)
{
    if (function_depth == 0) {
        fprintf(stderr, "winksh: local: can only be used in a function\n");
        return 1;
    }
    int result = 0;
    for (int i = 1; i < argc; i++) {
        char *equal = strchr(argv[i], '=');
        char *name = equal ? strndup(argv[i], (size_t)(equal - argv[i])) : xstrdup(argv[i]);
        if (!valid_identifier(name)) {
            fprintf(stderr, "winksh: local: invalid name: %s\n", name);
            free(name);
            result = 1;
            continue;
        }
        if (readonly_contains(name)) {
            fprintf(stderr, "winksh: local: %s: readonly variable\n", name);
            free(name);
            result = 1;
            continue;
        }
        const char *value = equal ? equal + 1 : (getenv(name) ? getenv(name) : "");
        env_backup_set(&function_local_backup, name, value);
        free(name);
    }
    return result;
}

static int builtin_mapfile(int argc, char **argv)
{
    int remove_delimiter = 0;
    long limit = 0;
    long skip = 0;
    long origin = 0;
    int input_fd = STDIN_FILENO;
    int delimiter = '\n';
    int index = 1;
    while (index < argc && argv[index][0] == '-') {
        if (!strcmp(argv[index], "--")) {
            index++;
            break;
        }
        if (!strcmp(argv[index], "-t")) {
            remove_delimiter = 1;
            index++;
        } else if (!strcmp(argv[index], "-n") || !strcmp(argv[index], "-s") ||
                   !strcmp(argv[index], "-O") || !strcmp(argv[index], "-u") ||
                   !strcmp(argv[index], "-d")) {
            const char *option = argv[index++];
            if (index >= argc) {
                fprintf(stderr, "winksh: mapfile: %s requires an argument\n", option);
                return 2;
            }
            char *end = NULL;
            errno = 0;
            long value = strtol(argv[index], &end, 10);
            if (!strcmp(option, "-n")) {
                if (errno || !end || *end || value < 0) return 2;
                limit = value;
            } else if (!strcmp(option, "-s")) {
                if (errno || !end || *end || value < 0) return 2;
                skip = value;
            } else if (!strcmp(option, "-O")) {
                if (errno || !end || *end || value < 0 || value >= MAX_ARRAY_ITEMS) return 2;
                origin = value;
            } else if (!strcmp(option, "-u")) {
                if (errno || !end || *end || value < 0) return 2;
                input_fd = (int)value;
            } else {
                delimiter = argv[index][0] ? (unsigned char)argv[index][0] : 0;
            }
            index++;
        } else {
            fprintf(stderr, "winksh: mapfile: invalid option: %s\n", argv[index]);
            return 2;
        }
    }
    const char *array_name = index < argc ? argv[index] : "MAPFILE";
    if (!valid_identifier(array_name)) {
        fprintf(stderr, "winksh: mapfile: invalid array name: %s\n", array_name);
        return 2;
    }
    int duplicated = dup(input_fd);
    if (duplicated < 0) {
        fprintf(stderr, "winksh: mapfile: descriptor %d: %s\n", input_fd, strerror(errno));
        return 1;
    }
    FILE *input = fdopen(duplicated, "r");
    if (!input) {
        close(duplicated);
        return 1;
    }
    char *line = NULL;
    size_t capacity = 0;
    ssize_t length;
    long skipped = 0;
    while (skipped < skip && (length = getdelim(&line, &capacity, delimiter, input)) >= 0)
        skipped++;
    StringVec values = {0};
    long read_count = 0;
    int result = 0;
    while ((limit == 0 || read_count < limit) &&
           (length = getdelim(&line, &capacity, delimiter, input)) >= 0) {
        if (remove_delimiter && length > 0 && (unsigned char)line[length - 1] == (unsigned char)delimiter)
            line[--length] = 0;
        vec_push(&values, line);
        read_count++;
        if ((size_t)origin + values.n > MAX_ARRAY_ITEMS) {
            fprintf(stderr, "winksh: mapfile: array limit exceeded\n");
            result = 1;
            break;
        }
    }
    if (ferror(input)) {
        fprintf(stderr, "winksh: mapfile: %s\n", strerror(errno));
        result = 1;
    }
    free(line);
    fclose(input);
    if (result == 0 && origin > 0) {
        StringVec combined = {0};
        int old_index = array_find(array_name);
        for (long i = 0; i < origin; i++) {
            if (old_index >= 0 && (size_t)i < arrays[old_index].count)
                vec_push(&combined, arrays[old_index].items[i]);
            else
                vec_push(&combined, "");
        }
        for (size_t i = 0; i < values.n; i++)
            vec_push(&combined, values.v[i]);
        result = array_replace(array_name, &combined);
        vec_free(&combined);
    } else if (result == 0) {
        result = array_replace(array_name, &values);
    }
    vec_free(&values);
    return result;
}

static int shell_normalize_path(const char *base, const char *path, char *out, size_t out_size)
{
    if (!path || !*path || !out || out_size < 2)
        return -1;
    char combined[PATH_MAX * 2];
    if (path[0] == '/') {
        if (snprintf(combined, sizeof(combined), "%s", path) >= (int)sizeof(combined))
            return -1;
    } else {
        char cwd[PATH_MAX];
        const char *origin = base;
        if (!origin || origin[0] != '/') {
            if (!getcwd(cwd, sizeof(cwd)))
                return -1;
            origin = cwd;
        }
        if (snprintf(combined, sizeof(combined), "%s/%s", origin, path) >= (int)sizeof(combined))
            return -1;
    }
    char *components[PATH_MAX / 2];
    size_t count = 0;
    char *cursor = combined;
    while (*cursor) {
        while (*cursor == '/') cursor++;
        if (!*cursor) break;
        char *start = cursor;
        while (*cursor && *cursor != '/') cursor++;
        if (*cursor) *cursor++ = 0;
        if (!strcmp(start, "."))
            continue;
        if (!strcmp(start, "..")) {
            if (count) count--;
            continue;
        }
        if (count >= sizeof(components) / sizeof(components[0]))
            return -1;
        components[count++] = start;
    }
    size_t used = 0;
    out[used++] = '/';
    out[used] = 0;
    for (size_t i = 0; i < count; i++) {
        size_t part = strlen(components[i]);
        if (used + part + (i + 1 < count ? 1 : 0) >= out_size)
            return -1;
        memcpy(out + used, components[i], part);
        used += part;
        if (i + 1 < count)
            out[used++] = '/';
        out[used] = 0;
    }
    return 0;
}

static int shell_logical_pwd(char *out, size_t out_size)
{
    const char *pwd = getenv("PWD");
    struct stat logical_status, current_status;
    if (pwd && pwd[0] == '/' && stat(pwd, &logical_status) == 0 &&
        stat(".", &current_status) == 0 && logical_status.st_dev == current_status.st_dev &&
        logical_status.st_ino == current_status.st_ino) {
        if (snprintf(out, out_size, "%s", pwd) >= (int)out_size)
            return -1;
        return 0;
    }
    return getcwd(out, out_size) ? 0 : -1;
}

static int printf_escape_one(const char *text, size_t *position)
{
    char next = text[++(*position)];
    if (!next) { putchar('\\'); return 0; }
    if (next == 'a') putchar('\a');
    else if (next == 'b') putchar('\b');
    else if (next == 'e' || next == 'E') putchar(27);
    else if (next == 'f') putchar('\f');
    else if (next == 'n') putchar('\n');
    else if (next == 'r') putchar('\r');
    else if (next == 't') putchar('\t');
    else if (next == 'v') putchar('\v');
    else if (next == 'c') return 1;
    else if (next == 'x') {
        unsigned value = 0;
        int digits = 0;
        while (digits < 2 && isxdigit((unsigned char)text[*position + 1])) {
            char digit = text[++(*position)];
            value = value * 16U + (unsigned)(isdigit((unsigned char)digit) ? digit - '0' : tolower((unsigned char)digit) - 'a' + 10);
            digits++;
        }
        if (digits) putchar((int)value);
        else putchar('x');
    } else if (next >= '0' && next <= '7') {
        unsigned value = (unsigned)(next - '0');
        int digits = 1;
        while (digits < 3 && text[*position + 1] >= '0' && text[*position + 1] <= '7') {
            value = value * 8U + (unsigned)(text[++(*position)] - '0');
            digits++;
        }
        putchar((int)(value & 0xffU));
    } else {
        putchar(next);
    }
    return 0;
}

static int printf_emit_escapes(const char *text)
{
    for (size_t i = 0; text[i]; i++) {
        if (text[i] == '\\') {
            if (printf_escape_one(text, &i))
                return 1;
            continue;
        }
        putchar((unsigned char)text[i]);
    }
    return 0;
}

static int builtin_printf(int argc, char **argv)
{
    if (argc < 2) return 0;
    const char *format = argv[1];
    int argument = 2;
    do {
        int before = argument;
        for (size_t i = 0; format[i];) {
            if (format[i] == '\\') {
                if (printf_escape_one(format, &i)) return 0;
                i++;
                continue;
            }
            if (format[i] != '%') {
                putchar((unsigned char)format[i++]);
                continue;
            }
            i++;
            if (format[i] == '%') { putchar('%'); i++; continue; }
            size_t start = i - 1;
            while (format[i] && strchr("-+ #0.123456789", format[i])) i++;
            while (format[i] && strchr("hljztL", format[i])) i++;
            char specifier = format[i];
            if (!specifier) { putchar('%'); break; }
            i++;
            if (specifier == 'b') {
                const char *value = argument < argc ? argv[argument++] : "";
                if (printf_emit_escapes(value)) return 0;
                continue;
            }
            if (specifier == 'q') {
                const char *value = argument < argc ? argv[argument++] : "";
                char *quoted = shell_quote_argument(value);
                fputs(quoted ? quoted : "''", stdout);
                free(quoted);
                continue;
            }
            if (!strchr("scdiuoxXfFeEgG", specifier)) {
                putchar('%');
                putchar(specifier);
                continue;
            }
            char form[64];
            size_t output = 0;
            form[output++] = '%';
            for (size_t j = start + 1; j < i - 1 && output + 2 < sizeof(form); j++)
                if (!strchr("hljztL", format[j])) form[output++] = format[j];
            form[output++] = specifier;
            form[output] = 0;
            const char *value = argument < argc ? argv[argument++] : "";
            if (specifier == 's') printf(form, value);
            else if (specifier == 'c') printf(form, value[0] ? (unsigned char)value[0] : 0);
            else if (strchr("di", specifier)) printf(form, (int)strtoll(value, NULL, 0));
            else if (strchr("uoxX", specifier)) printf(form, (unsigned int)strtoull(value, NULL, 0));
            else printf(form, strtod(value, NULL));
        }
        if (argument == before) break;
    } while (argument < argc);
    return ferror(stdout) ? 1 : 0;
}

static int run_source_file(int argc, char **argv)
{
    if (argc < 2) {
        fprintf(stderr, "winksh: %s: filename required\n", argv[0]);
        return 2;
    }
    if (source_depth >= MAX_SOURCE_DEPTH) {
        fprintf(stderr, "winksh: source: maximum nesting depth exceeded\n");
        return 2;
    }
    char **saved_positional = positional;
    int saved_count = positional_count;
    int saved_pending = source_return_pending;
    int saved_status = source_return_status;
    if (argc > 2) {
        positional_count = argc - 2;
        positional = calloc((size_t)positional_count + 1, sizeof(char *));
        if (!positional) {
            positional = saved_positional;
            positional_count = saved_count;
            return 125;
        }
        for (int i = 0; i < positional_count; i++)
            positional[i] = xstrdup(argv[i + 2]);
    }
    source_function_levels[source_depth] = function_depth;
    source_depth++;
    source_return_pending = 0;
    source_return_status = 0;
    int result = run_script(argv[1]);
    if (source_return_pending)
        result = source_return_status;
    source_depth--;
    source_return_pending = saved_pending;
    source_return_status = saved_status;
    if (argc > 2) {
        for (int i = 0; i < positional_count; i++) free(positional[i]);
        free(positional);
        positional = saved_positional;
        positional_count = saved_count;
    }
    return result;
}

static int builtin_run(int argc, char **argv)
{
    const char *cmd = argv[0];
    if (!strcmp(cmd, ":")) return 0;
    if (!strcmp(cmd, "true")) return 0;
    if (!strcmp(cmd, "alias")) return builtin_alias(argc, argv);
    if (!strcmp(cmd, "hash")) return builtin_hash(argc, argv);
    if (!strcmp(cmd, "mapfile") || !strcmp(cmd, "readarray")) return builtin_mapfile(argc, argv);
    if (!strcmp(cmd, "builtin")) {
        if (argc < 2) { fprintf(stderr, "winksh: builtin: command required\n"); return 2; }
        if (!is_builtin(argv[1]) || !strcmp(argv[1], "builtin")) {
            fprintf(stderr, "winksh: builtin: %s: not a built-in command\n", argv[1]);
            return 1;
        }
        return builtin_run(argc - 1, argv + 1);
    }
    if (!strcmp(cmd, "unalias")) return builtin_unalias(argc, argv);
    if (!strcmp(cmd, "readonly")) return builtin_readonly(argc, argv);
    if (!strcmp(cmd, "trap")) return builtin_trap(argc, argv);
    if (!strcmp(cmd, "help") || !strcmp(cmd, "winkhelp")) return builtin_help(argc, argv);
    if (!strcmp(cmd, "false")) return 1;
    if (!strcmp(cmd, "exit") || !strcmp(cmd, "logout")) {
        int code = argc > 1 ? (int)strtol(argv[1], NULL, 10) : last_status;
        if (code < 0) code = 256 + code % 256;
        should_exit = 1;
        exit_status = code & 255;
        return exit_status;
    }
    if (!strcmp(cmd, "return")) {
        int status = argc > 1 ? (int)strtol(argv[1], NULL, 10) : last_status;
        status &= 255;
        if (source_depth > 0 && function_depth <= source_function_levels[source_depth - 1]) {
            source_return_status = status;
            source_return_pending = 1;
            return status;
        }
        if (function_depth == 0) {
            fprintf(stderr, "winksh: return: not in a function or sourced file\n");
            return 2;
        }
        function_return_status = status;
        function_return_pending = 1;
        return function_return_status;
    }
    if (!strcmp(cmd, "local")) return builtin_local(argc, argv);
    if (!strcmp(cmd, "break") || !strcmp(cmd, "continue")) {
        int is_break = !strcmp(cmd, "break");
        int levels = 1;
        if (argc > 2) {
            fprintf(stderr, "winksh: %s: too many arguments\n", cmd);
            return 2;
        }
        if (argc == 2) {
            char *end = NULL;
            errno = 0;
            long parsed = strtol(argv[1], &end, 10);
            if (errno || !end || *end || parsed < 1 || parsed > INT_MAX) {
                fprintf(stderr, "winksh: %s: numeric argument required\n", cmd);
                return 2;
            }
            levels = (int)parsed;
        }
        if (!loop_depth) {
            fprintf(stderr, "winksh: %s: not in a loop\n", cmd);
            return 2;
        }
        if (levels > loop_depth) {
            fprintf(stderr, "winksh: %s: only %d loop level%s available\n",
                    cmd, loop_depth, loop_depth == 1 ? "" : "s");
            return 2;
        }
        if (is_break) loop_break = levels;
        else loop_continue = levels;
        return 0;
    }
    if (!strcmp(cmd, "cd")) {
        int physical = 0;
        int index = 1;
        while (index < argc) {
            if (!strcmp(argv[index], "-L")) physical = 0;
            else if (!strcmp(argv[index], "-P")) physical = 1;
            else if (!strcmp(argv[index], "--")) { index++; break; }
            else if (argv[index][0] == '-' && argv[index][1]) {
                fprintf(stderr, "winksh: cd: invalid option: %s\n", argv[index]);
                return 2;
            } else break;
            index++;
        }
        if (argc - index > 1) {
            fprintf(stderr, "winksh: cd: too many arguments\n");
            return 1;
        }
        char old[PATH_MAX], now[PATH_MAX], logical_target[PATH_MAX];
        if (shell_logical_pwd(old, sizeof(old)) < 0) old[0] = 0;
        const char *dest = index < argc ? argv[index] : getenv("HOME");
        int print_target = 0;
        if (!dest || !*dest) dest = "/";
        if (!strcmp(dest, "-")) {
            dest = getenv("OLDPWD");
            if (!dest || !*dest) {
                fprintf(stderr, "winksh: cd: OLDPWD not set\n");
                return 1;
            }
            print_target = 1;
        }
        const char *target = dest;
        if (!physical) {
            if (shell_normalize_path(old, dest, logical_target, sizeof(logical_target)) < 0) {
                fprintf(stderr, "winksh: cd: path is too long\n");
                return 1;
            }
            target = logical_target;
        }
        if (chdir(target) < 0) {
            fprintf(stderr, "winksh: cd: %s: %s\n", dest, strerror(errno));
            return 1;
        }
        command_hash_clear();
        int path_ok = physical ? getcwd(now, sizeof(now)) != NULL :
                      (snprintf(now, sizeof(now), "%s", logical_target) < (int)sizeof(now));
        if (path_ok) {
            if (old[0]) setenv("OLDPWD", old, 1);
            setenv("PWD", now, 1);
        }
        if (print_target) puts(path_ok ? now : target);
        return 0;
    }
    if (!strcmp(cmd, "pwd")) {
        int physical = 0;
        for (int i = 1; i < argc; i++) {
            if (!strcmp(argv[i], "-P")) physical = 1;
            else if (!strcmp(argv[i], "-L")) physical = 0;
            else if (!strcmp(argv[i], "--")) break;
            else {
                fprintf(stderr, "winksh: pwd: invalid option: %s\n", argv[i]);
                return 2;
            }
        }
        char cwd[PATH_MAX];
        int result = physical ? (getcwd(cwd, sizeof(cwd)) ? 0 : -1) : shell_logical_pwd(cwd, sizeof(cwd));
        if (result == 0) { puts(cwd); return 0; }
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
    if (!strcmp(cmd, "printf")) return builtin_printf(argc, argv);
    if (!strcmp(cmd, "declare") || !strcmp(cmd, "typeset")) {
        if (argc == 3 && !strcmp(argv[1], "-a")) {
            if (array_create(argv[2]) < 0) return 1;
            return 0;
        }
        if (argc == 2 && !strcmp(argv[1], "-p")) {
            for (size_t i = 0; i < array_count; i++) {
                printf("declare -a %s=(", arrays[i].name);
                for (size_t j = 0; j < arrays[i].count; j++) {
                    char *quoted = shell_quote_argument(arrays[i].items[j]);
                    printf("%s%s", j ? " " : "", quoted ? quoted : "''");
                    free(quoted);
                }
                puts(")");
            }
            return 0;
        }
        if (argc == 1 || (argc == 2 && !strcmp(argv[1], "-f"))) {
            function_list();
            return 0;
        }
        if (argc == 2 && !strcmp(argv[1], "-F")) {
            for (size_t i = 0; i < function_count; i++) puts(functions[i].name);
            return 0;
        }
        fprintf(stderr, "winksh: %s: supported form is -f or -F\n", cmd);
        return 2;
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
                if (readonly_contains(name)) { fprintf(stderr, "winksh: export: %s: readonly variable\n", name); free(name); return 1; }
                if (setenv(name, eq+1, 1) < 0) { fprintf(stderr, "winksh: export: %s: %s\n", name, strerror(errno)); free(name); return 1; }
                free(name);
            } else {
                if (!valid_identifier(argv[i])) { fprintf(stderr, "winksh: export: invalid name: %s\n", argv[i]); return 1; }
                const char *v = getenv(argv[i]);
                if (!v && !readonly_contains(argv[i]) && setenv(argv[i], "", 1) < 0) return 1;
            }
        }
        return 0;
    }
    if (!strcmp(cmd, "unset")) {
        int result = 0;
        int function_mode = argc > 1 && !strcmp(argv[1], "-f");
        int first = function_mode ? 2 : 1;
        for (int i = first; i < argc; i++) {
            if (function_mode) {
                result |= function_remove(argv[i]);
                continue;
            }
            int array_index = array_find(argv[i]);
            if (array_index >= 0 && !readonly_contains(argv[i])) {
                array_clear_items(&arrays[array_index]);
                continue;
            }
            if (readonly_contains(argv[i])) {
                fprintf(stderr, "winksh: unset: %s: readonly variable\n", argv[i]);
                result = 1;
            } else if (!valid_identifier(argv[i])) {
                fprintf(stderr, "winksh: unset: invalid name: %s\n", argv[i]);
                result = 1;
            } else {
                unsetenv(argv[i]);
            }
        }
        return result;
    }
    if (!strcmp(cmd, "env")) {
        extern char **environ;
        for (char **e = environ; *e; e++) puts(*e);
        return 0;
    }
    if (!strcmp(cmd, "set")) return builtin_set(argc, argv);
    if (!strcmp(cmd, "shift")) {
        int amount = argc > 1 ? (int)strtol(argv[1], NULL, 10) : 1;
        if (amount < 0 || amount > positional_count) { fprintf(stderr, "winksh: shift: invalid count\n"); return 1; }
        for (int i = 0; i < amount; i++) free(positional[i]);
        memmove(positional, positional + amount, (size_t)(positional_count - amount) * sizeof(char *));
        positional_count -= amount;
        return 0;
    }
    if (!strcmp(cmd, "history")) return builtin_history(argc, argv);
    if (!strcmp(cmd, "winkfetch")) return winkfetch_builtin(argc, argv);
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
    if (!strcmp(cmd, "winkabout")) {
        wink_print_logo();
        printf("\nWinkLinuxC with WinkShell %s\n", VERSION);
        puts("A custom command shell built for WinkLinuxC.");
        puts("Run 'help' for the command reference.");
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
    if (!strcmp(cmd, "which") || !strcmp(cmd, "type")) {
        int status = 0;
        int all = 0;
        int path_only = 0;
        int brief = 0;
        int first = 1;
        for (; first < argc && argv[first][0] == '-'; first++) {
            if (!strcmp(argv[first], "-a")) all = 1;
            else if (!strcmp(argv[first], "-p")) path_only = 1;
            else if (!strcmp(argv[first], "-t")) brief = 1;
            else if (!strcmp(argv[first], "--")) { first++; break; }
            else break;
        }
        for (int i = first; i < argc; i++) {
            const char *alias = alias_lookup(argv[i]);
            if (alias && !path_only) {
                if (brief) puts("alias");
                else printf("%s is aliased to `%s'\n", argv[i], alias);
                if (!all) continue;
            }
            int function_index = function_find(argv[i]);
            if (function_index >= 0 && !path_only) {
                if (brief) puts("function");
                else printf("%s is a shell function\n", argv[i]);
                if (!all) continue;
            }
            if (!path_only && is_builtin(argv[i])) {
                if (brief) puts("builtin");
                else printf("%s is a shell builtin\n", argv[i]);
                if (!all) continue;
            }
            char path[PATH_MAX];
            if (path_search(argv[i], path, sizeof(path))) {
                if (brief) puts("file");
                else puts(path);
            } else if (!alias && !is_builtin(argv[i])) {
                fprintf(stderr, "%s: not found\n", argv[i]);
                status = 1;
            }
        }
        if (first >= argc) {
            fprintf(stderr, "usage: %s [-a] NAME...\n", cmd);
            return 2;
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
    if (!strcmp(cmd, "read")) return builtin_read(argc, argv);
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
    if (!strcmp(cmd, "source") || !strcmp(cmd, "."))
        return run_source_file(argc, argv);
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
    while (job_count >= MAX_JOBS) {
        int removed = 0;
        for (int i = 0; i < job_count; i++) {
            if (jobs[i].completed) {
                job_remove(i);
                removed = 1;
                break;
            }
        }
        if (!removed) {
            fprintf(stderr, "winksh: job table full\n");
            return -1;
        }
    }
    Job *j = &jobs[job_count++];
    j->id = next_job_id++;
    j->pgid = pgid;
    j->command = xstrdup(command ? command : "background job");
    j->running = running;
    j->completed = 0;
    j->status = 0;
    return j->id;
}

static int job_find(const char *s)
{
    if (!s || !*s) return job_count ? job_count - 1 : -1;
    int explicit_job = *s == '%';
    if (explicit_job) s++;
    char *end = NULL;
    errno = 0;
    long value = strtol(s, &end, 10);
    if (errno || !end || *end || value <= 0) return -1;
    for (int i = 0; i < job_count; i++)
        if (jobs[i].id == value) return i;
    if (!explicit_job)
        for (int i = 0; i < job_count; i++)
            if (jobs[i].pgid == (pid_t)value) return i;
    return -1;
}

static void reap_jobs(void)
{
    for (int i = 0; i < job_count; i++) {
        if (jobs[i].completed)
            continue;
        int completed = 0;
        int result = jobs[i].status;
        for (;;) {
            int status = 0;
            pid_t r = waitpid(-jobs[i].pgid, &status, WNOHANG | WUNTRACED);
            if (r == 0)
                break;
            if (r < 0) {
                if (errno == ECHILD)
                    completed = 1;
                break;
            }
            if (WIFSTOPPED(status)) {
                jobs[i].running = 0;
                break;
            }
            if (WIFEXITED(status)) {
                result = WEXITSTATUS(status);
                continue;
            }
            if (WIFSIGNALED(status)) {
                result = 128 + WTERMSIG(status);
                continue;
            }
        }
        if (completed) {
            jobs[i].completed = 1;
            jobs[i].running = 0;
            jobs[i].status = result;
            printf("[%d] Done                 %s\n", jobs[i].id, jobs[i].command);
        }
    }
}

static int wait_job_index(int index, int foreground)
{
    if (index < 0 || index >= job_count) return 1;
    if (jobs[index].completed) {
        int result = jobs[index].status;
        job_remove(index);
        return result;
    }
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
    for (int i = 0; i < job_count; i++) {
        const char *state = jobs[i].completed ? "Done" : jobs[i].running ? "Running" : "Stopped";
        printf("[%d] %s\t%ld\t%s\n", jobs[i].id, state, (long)jobs[i].pgid, jobs[i].command);
    }
    return 0;
}

static int builtin_kill(int argc, char **argv)
{
    int sig = SIGTERM, start = 1;
    if (argc < 2) { fprintf(stderr, "winksh: kill: usage: kill [-SIGNAL] pid...\n"); return 2; }
    if (argv[1][0] == '-') {
        const char *s = argv[1] + 1;
        if (!strcmp(s, "0")) sig = 0;
        else {
            sig = trap_signal_number(s);
            if (sig < 0) {
                char *end;
                long value = strtol(s, &end, 10);
                if (*end || value < 0 || value >= NSIG) {
                    fprintf(stderr, "winksh: kill: invalid signal\n");
                    return 2;
                }
                sig = (int)value;
            }
        }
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

static int heredoc_append(char **buffer, size_t *length, size_t *capacity, const char *text, size_t amount)
{
    if (*length > SIZE_MAX - amount - 1)
        return -1;
    size_t required = *length + amount + 1;
    if (required > *capacity) {
        size_t next = *capacity ? *capacity : 256;
        while (next < required) {
            if (next > SIZE_MAX / 2)
                return -1;
            next *= 2;
        }
        *buffer = xrealloc(*buffer, next);
        *capacity = next;
    }
    memcpy(*buffer + *length, text, amount);
    *length += amount;
    (*buffer)[*length] = 0;
    return 0;
}

static char *expand_heredoc_body(const char *source)
{
    char *output = NULL;
    size_t length = 0, capacity = 0;
    for (size_t i = 0; source[i];) {
        if (source[i] == '\\' && source[i+1] &&
            (source[i+1] == '$' || source[i+1] == '`' || source[i+1] == '\\')) {
            if (heredoc_append(&output, &length, &capacity, source + i + 1, 1) < 0) goto fail;
            i += 2;
            continue;
        }
        if (source[i] == '$' && source[i+1] == '(' && source[i+2] == '(') {
            size_t end = find_arithmetic_end(source, i + 3);
            size_t start = i + 3;
            size_t expr_length = end > start ? end - start - 1 : 0;
            char *expression = strndup(source + start, expr_length);
            int ok = 0;
            long long number = arithmetic_value(expression, &ok);
            char value[64];
            snprintf(value, sizeof(value), "%lld", number);
            if (ok && heredoc_append(&output, &length, &capacity, value, strlen(value)) < 0) {
                free(expression);
                goto fail;
            }
            if (!ok) expansion_error = 1;
            free(expression);
            i = source[end] == ')' ? end + 1 : end;
            continue;
        }
        if (source[i] == '$' && source[i+1] == '(') {
            size_t end = find_command_end(source, i + 2);
            char *command = strndup(source + i + 2, end - i - 2);
            char *value = capture_command(command);
            if (heredoc_append(&output, &length, &capacity, value, strlen(value)) < 0) {
                free(command);
                free(value);
                goto fail;
            }
            free(command);
            free(value);
            i = source[end] == ')' ? end + 1 : end;
            continue;
        }
        if (source[i] == '`') {
            size_t end = i + 1;
            while (source[end] && source[end] != '`') {
                if (source[end] == '\\' && source[end+1]) end++;
                end++;
            }
            char *command = strndup(source + i + 1, end - i - 1);
            char *value = capture_command(command);
            if (heredoc_append(&output, &length, &capacity, value, strlen(value)) < 0) {
                free(command);
                free(value);
                goto fail;
            }
            free(command);
            free(value);
            i = source[end] == '`' ? end + 1 : end;
            continue;
        }
        if (source[i] == '$') {
            char *value = NULL;
            size_t next = parse_parameter(source, i, &value);
            if (next > i + 1) {
                if (heredoc_append(&output, &length, &capacity, value, strlen(value)) < 0) {
                    free(value);
                    goto fail;
                }
                free(value);
                i = next;
                continue;
            }
        }
        if (heredoc_append(&output, &length, &capacity, source + i, 1) < 0)
            goto fail;
        i++;
    }
    return output ? output : xstrdup("");
fail:
    free(output);
    return NULL;
}

static int apply_redirections(Redir *r)
{
    for (; r; r = r->next) {
        if (r->type == RD_HEREDOC || r->type == RD_HEREDOC_STRIP) {
            char *body = r->quoted ? xstrdup(r->target ? r->target : "") : expand_heredoc_body(r->target ? r->target : "");
            if (!body)
                return -1;
            FILE *temporary = tmpfile();
            if (!temporary) {
                fprintf(stderr, "winksh: here-document: %s\n", strerror(errno));
                free(body);
                return -1;
            }
            size_t amount = strlen(body);
            int ok = fwrite(body, 1, amount, temporary) == amount && fflush(temporary) == 0 &&
                     fseek(temporary, 0, SEEK_SET) == 0 && dup2(fileno(temporary), STDIN_FILENO) >= 0;
            free(body);
            if (!ok) {
                fprintf(stderr, "winksh: here-document: %s\n", strerror(errno));
                fclose(temporary);
                return -1;
            }
            fclose(temporary);
            continue;
        }
        if (r->type == RD_ERR_DUP) {
            if (dup2(STDOUT_FILENO, STDERR_FILENO) < 0) { perror("2>&1"); return -1; }
            continue;
        }
        StringVec fields = {0};
        expansion_error = 0;
        expand_word(r->target, &fields);
        if (expansion_error || fields.n != 1) {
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
static int run_function(size_t index, int argc, char **argv, int child_context);

static int run_simple_internal(Ast *a, int child_context)
{
    expansion_error = 0;
    EnvBackup *backup = NULL;
    size_t first_command = 0;
    for (; first_command < a->word_count; first_command++) {
        char *array_name = NULL;
        size_t array_position = 0;
        const char *array_value = NULL;
        int array_assignment = parse_array_assignment(a->words[first_command], &array_name, &array_position, &array_value);
        if (array_assignment < 0) {
            env_backup_restore(backup);
            return 1;
        }
        if (array_assignment > 0) {
            StringVec expanded_array_value = {0};
            expand_word(array_value, &expanded_array_value);
            size_t value_length = 1;
            for (size_t j = 0; j < expanded_array_value.n; j++) value_length += strlen(expanded_array_value.v[j]) + (j != 0);
            char *joined_value = calloc(1, value_length);
            if (!joined_value) { vec_free(&expanded_array_value); free(array_name); env_backup_restore(backup); return 125; }
            for (size_t j = 0; j < expanded_array_value.n; j++) { if (j) strcat(joined_value, " "); strcat(joined_value, expanded_array_value.v[j]); }
            int array_result = expansion_error ? 1 : array_set(array_name, array_position, joined_value);
            free(joined_value);
            free(array_name);
            vec_free(&expanded_array_value);
            if (array_result) { env_backup_restore(backup); return array_result; }
            first_command++;
            continue;
        }
        char *eq = strchr(a->words[first_command], '=');
        if (!eq) break;
        char *name = strndup(a->words[first_command], (size_t)(eq - a->words[first_command]));
        if (!valid_identifier(name)) { free(name); break; }
        StringVec vals = {0};
        expand_word(eq + 1, &vals);
        if (expansion_error) {
            vec_free(&vals);
            free(name);
            env_backup_restore(backup);
            return 1;
        }
        size_t total = 1;
        for (size_t j = 0; j < vals.n; j++) total += strlen(vals.v[j]) + (j != 0);
        char *value = calloc(1, total);
        if (!value) { perror("winksh"); exit(125); }
        for (size_t j = 0; j < vals.n; j++) { if (j) strcat(value, " "); strcat(value, vals.v[j]); }
        if (readonly_contains(name)) {
            fprintf(stderr, "winksh: %s: readonly variable\n", name);
            free(value);
            free(name);
            vec_free(&vals);
            env_backup_restore(backup);
            return 1;
        }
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
    if (expansion_error) {
        free_argv(argv, argc);
        env_backup_restore(backup);
        if (shell_nounset && !child_context) {
            should_exit = 1;
            exit_status = 1;
        }
        return 1;
    }
    if (!argc) { free_argv(argv, argc); env_backup_restore(backup); return 0; }
    int force_external = 0;
    if (!strcmp(argv[0], "command")) {
        int command_index = 1;
        int query_mode = 0;
        int use_default_path = 0;
        while (command_index < argc) {
            if (!strcmp(argv[command_index], "-p")) {
                use_default_path = 1;
                command_index++;
            } else if (!strcmp(argv[command_index], "-v")) {
                query_mode = 1;
                command_index++;
                break;
            } else if (!strcmp(argv[command_index], "-V")) {
                query_mode = 2;
                command_index++;
                break;
            } else if (!strcmp(argv[command_index], "--")) {
                command_index++;
                break;
            } else {
                break;
            }
        }
        if (use_default_path)
            env_backup_set(&backup, "PATH", "/bin:/sbin:/usr/bin:/usr/sbin");
        if (query_mode) {
            int status = 0;
            for (int i = command_index; i < argc; i++) {
                const char *name = argv[i];
                const char *alias = alias_lookup(name);
                int function_found = function_find(name) >= 0;
                int builtin_found = is_builtin(name);
                char path[PATH_MAX];
                int external_found = path_search(name, path, sizeof(path));
                if (alias) {
                    if (query_mode == 1) printf("alias %s='%s'\n", name, alias);
                    else printf("%s is aliased to `%s'\n", name, alias);
                } else if (function_found) {
                    if (query_mode == 1) puts(name);
                    else printf("%s is a shell function\n", name);
                } else if (builtin_found) {
                    if (query_mode == 1) puts(name);
                    else printf("%s is a shell built-in\n", name);
                } else if (external_found) {
                    if (query_mode == 1) puts(path);
                    else printf("%s is %s\n", name, path);
                } else {
                    if (query_mode == 2)
                        fprintf(stderr, "command: %s: not found\n", name);
                    status = 1;
                }
            }
            free_argv(argv, argc);
            env_backup_restore(backup);
            return status;
        }
        if (command_index >= argc) {
            free_argv(argv, argc);
            env_backup_restore(backup);
            return 0;
        }
        for (int i = 0; i < command_index; i++)
            free(argv[i]);
        memmove(argv, argv + command_index, (size_t)(argc - command_index + 1) * sizeof(char *));
        argc -= command_index;
        force_external = 1;
    }
    if (!strcmp(argv[0], "exec")) {
        if (argc == 1) {
            int result = apply_redirections(a->redirs) < 0 ? 1 : 0;
            fflush(NULL);
            free_argv(argv, argc);
            env_backup_restore(backup);
            return result;
        }
        free(argv[0]);
        memmove(argv, argv + 1, (size_t)argc * sizeof(char *));
        argc--;
        force_external = 1;
        child_context = 1;
    }
    if (!force_external && alias_depth < MAX_ALIAS_DEPTH) {
        const char *replacement = alias_lookup(argv[0]);
        if (replacement) {
            size_t capacity = strlen(replacement) + 2;
            char *expanded = malloc(capacity);
            if (!expanded) {
                free_argv(argv, argc);
                env_backup_restore(backup);
                return 125;
            }
            strcpy(expanded, replacement);
            for (int i = 1; i < argc; i++) {
                char *quoted = shell_quote_argument(argv[i]);
                if (!quoted) {
                    free(expanded);
                    free_argv(argv, argc);
                    env_backup_restore(backup);
                    return 125;
                }
                size_t need = strlen(expanded) + strlen(quoted) + 2;
                if (need > capacity) {
                    capacity = need * 2;
                    expanded = xrealloc(expanded, capacity);
                }
                strcat(expanded, " ");
                strcat(expanded, quoted);
                free(quoted);
            }
            alias_depth++;
            int alias_status = execute_text(expanded);
            alias_depth--;
            free(expanded);
            free_argv(argv, argc);
            env_backup_restore(backup);
            return alias_status;
        }
    }
    if (shell_xtrace) {
        fputs("+", stderr);
        for (int i = 0; i < argc; i++) fprintf(stderr, " %s", argv[i]);
        fputc('\n', stderr);
    }
    int function_index = force_external ? -1 : function_find(argv[0]);
    if (function_index >= 0) {
        if (function_depth >= MAX_FUNCTION_DEPTH) {
            fprintf(stderr, "winksh: %s: maximum function recursion depth exceeded\n", argv[0]);
            free_argv(argv, argc);
            env_backup_restore(backup);
            return 2;
        }
        int result = run_function((size_t)function_index, argc, argv, child_context);
        free_argv(argv, argc);
        env_backup_restore(backup);
        return result;
    }
    int builtin = !force_external && is_builtin(argv[0]);
    if (child_context) {
        if (apply_redirections(a->redirs) < 0) { free_argv(argv, argc); env_backup_restore(backup); return 1; }
        int result;
        if (builtin) result = builtin_run(argc, argv);
        else {
            char executable[PATH_MAX];
            fflush(NULL);
            if (path_search(argv[0], executable, sizeof(executable)))
                execv(executable, argv);
            else
                errno = ENOENT;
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
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        fprintf(stderr, "winksh: fork: %s\n", strerror(errno));
        free_argv(argv, argc); env_backup_restore(backup); return 1;
    }
    if (pid == 0) {
        setpgid(0, 0);
        signal(SIGINT, SIG_DFL); signal(SIGQUIT, SIG_DFL); signal(SIGTSTP, SIG_DFL); signal(SIGTTIN, SIG_DFL); signal(SIGTTOU, SIG_DFL);
        if (apply_redirections(a->redirs) < 0) _exit(1);
        fflush(NULL);
        char executable[PATH_MAX];
        if (path_search(argv[0], executable, sizeof(executable)))
            execv(executable, argv);
        else
            errno = ENOENT;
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

static int run_simple(Ast *a, int child_context)
{
    int outermost = run_simple_depth == 0;
    run_simple_depth++;
    int result = run_simple_internal(a, child_context);
    run_simple_depth--;
    if (outermost)
        process_substitution_cleanup();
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
    int *statuses = calloc(count, sizeof(int));
    int *status_ready = calloc(count, sizeof(int));
    if (!pipes || !pids || !statuses || !status_ready) {
        perror("winksh"); free(pipes); free(pids); free(statuses); free(status_ready); free(items); return 125;
    }
    for (size_t i = 0; i + 1 < count; i++) {
        if (pipe(pipes[i]) < 0) {
            perror("winksh: pipe");
            for (size_t j = 0; j < i; j++) { close(pipes[j][0]); close(pipes[j][1]); }
            free(pipes); free(pids); free(statuses); free(status_ready); free(items); return 1;
        }
    }
    fflush(NULL);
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
        int command_status = WIFEXITED(status) ? WEXITSTATUS(status) : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 0);
        for (size_t i = 0; i < launched; i++) {
            if (pids[i] == w) {
                statuses[i] = command_status;
                status_ready[i] = 1;
                break;
            }
        }
        if (w == pids[count-1])
            result = command_status;
    }
    if (shell_pipefail && finished == launched) {
        result = 0;
        for (size_t i = 0; i < launched; i++)
            if (status_ready[i] && statuses[i] != 0)
                result = statuses[i];
    }
    if (!child_context && interactive_shell) tcsetpgrp(shell_terminal, shell_pgid);
    free(items); free(pids); free(statuses); free(status_ready);
    return result;
}

static int run_ast(Ast *a, int child_context)
{
    if (!a) return last_status;
    if (!child_context && function_return_pending)
        return function_return_status;
    if (!child_context && source_return_pending)
        return source_return_status;
    int result = 0;
    switch (a->type) {
        case AST_FUNCTION:
            return function_store(a->name, a->left);
        case AST_GROUP:
            return run_ast(a->left, child_context);
        case AST_CONDITION: {
            StringVec expanded = {0};
            suppress_glob_expansion++;
            for (size_t i = 0; i < a->word_count; i++) {
                StringVec one = {0};
                expand_word(a->words[i], &one);
                for (size_t j = 0; j < one.n; j++) vec_push(&expanded, one.v[j]);
                vec_free(&one);
            }
            suppress_glob_expansion--;
            result = condition_eval_range(expanded.v, 0, expanded.n) ? 0 : 1;
            vec_free(&expanded);
            last_status = result;
            return result;
        }
        case AST_ARRAY_ASSIGN: {
            StringVec values = {0};
            for (size_t i = 0; i < a->word_count; i++) {
                StringVec expanded = {0};
                expand_word(a->words[i], &expanded);
                for (size_t j = 0; j < expanded.n; j++) vec_push(&values, expanded.v[j]);
                vec_free(&expanded);
            }
            if (expansion_error)
                result = 1;
            else
                result = array_replace(a->name, &values);
            vec_free(&values);
            last_status = result;
            return result;
        }
        case AST_ARITH: {
            size_t length = 1;
            for (size_t i = 0; i < a->word_count; i++) length += strlen(a->words[i]) + 1;
            char *expression = calloc(1, length);
            if (!expression) return 125;
            for (size_t i = 0; i < a->word_count; i++) {
                if (i) strcat(expression, " ");
                strcat(expression, a->words[i]);
            }
            int ok = 0;
            long long value = arithmetic_value(expression, &ok);
            if (!ok) fprintf(stderr, "winksh: invalid arithmetic expression: %s\n", expression);
            free(expression);
            result = ok && value != 0 ? 0 : 1;
            last_status = result;
            return result;
        }
        case AST_SIMPLE:
            result = run_simple(a, child_context);
            last_status = result;
            if (result != 0 && shell_errexit && !errexit_suppressed && !child_context) {
                should_exit = 1;
                exit_status = result & 255;
            }
            return result;
        case AST_PIPE:
            result = run_pipeline(a, child_context);
            last_status = result;
            if (result != 0 && shell_errexit && !errexit_suppressed && !child_context) {
                should_exit = 1;
                exit_status = result & 255;
            }
            return result;
        case AST_LIST:
            result = run_ast(a->left, child_context);
            last_status = result;
            if ((!child_context && should_exit) || function_return_pending || source_return_pending || loop_break || loop_continue)
                return function_return_pending ? function_return_status : source_return_pending ? source_return_status : result;
            result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_AND:
            errexit_suppressed++;
            result = run_ast(a->left, child_context);
            errexit_suppressed--;
            last_status = result;
            if (result == 0 && !loop_break && !loop_continue && !function_return_pending && !source_return_pending)
                result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_OR:
            errexit_suppressed++;
            result = run_ast(a->left, child_context);
            errexit_suppressed--;
            last_status = result;
            if (result != 0 && !loop_break && !loop_continue && !function_return_pending && !source_return_pending)
                result = run_ast(a->right, child_context);
            last_status = result;
            return result;
        case AST_IF:
            errexit_suppressed++;
            result = run_ast(a->left, child_context);
            errexit_suppressed--;
            last_status = result;
            if (result == 0) result = run_ast(a->right, child_context);
            else if (a->third) result = run_ast(a->third, child_context);
            else result = 0;
            last_status = result;
            return result;
        case AST_WHILE:
        case AST_UNTIL: {
            int until = a->type == AST_UNTIL;
            int body_ran = 0;
            loop_depth++;
            for (;;) {
                errexit_suppressed++;
                int condition = run_ast(a->left, child_context);
                errexit_suppressed--;
                last_status = condition;
                if ((!until && condition != 0) || (until && condition == 0)) {
                    if (!body_ran) result = condition;
                    break;
                }
                body_ran = 1;
                loop_break = 0;
                loop_continue = 0;
                result = run_ast(a->right, child_context);
                if (loop_break) { loop_break--; break; }
                if (loop_continue) {
                    loop_continue--;
                    if (loop_continue) break;
                    continue;
                }
                if (function_return_pending || source_return_pending || (should_exit && !child_context)) break;
            }
            loop_depth--;
            last_status = result;
            return result;
        }
        case AST_ARITH_FOR: {
            if (a->word_count != 3) return 2;
            int ok = 1;
            if (a->words[0][0]) arithmetic_value(a->words[0], &ok);
            if (!ok) { fprintf(stderr, "winksh: invalid arithmetic for initializer\n"); return 2; }
            result = 0;
            for (;;) {
                long long condition = 1;
                if (a->words[1][0]) condition = arithmetic_value(a->words[1], &ok);
                if (!ok) { fprintf(stderr, "winksh: invalid arithmetic for condition\n"); result = 2; break; }
                if (!condition) break;
                loop_depth++;
                result = run_ast(a->right, child_context);
                loop_depth--;
                if (loop_break) { loop_break--; break; }
                if (loop_continue) {
                    loop_continue--;
                    if (loop_continue) break;
                }
                if (function_return_pending || source_return_pending || (!child_context && should_exit)) break;
                if (a->words[2][0]) arithmetic_value(a->words[2], &ok);
                if (!ok) { fprintf(stderr, "winksh: invalid arithmetic for update\n"); result = 2; break; }
            }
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
                if (loop_break) { loop_break--; break; }
                if (loop_continue) {
                    loop_continue--;
                    if (loop_continue) break;
                    continue;
                }
                if (function_return_pending || source_return_pending || (should_exit && !child_context)) break;
            }
            loop_depth--;
            vec_free(&values);
            last_status = result;
            return result;
        }
        case AST_SELECT: {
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
            if (expansion_error) {
                vec_free(&values);
                return 1;
            }
            loop_depth++;
            char *line = NULL;
            size_t capacity = 0;
            const char *prompt = getenv("PS3");
            if (!prompt) prompt = "#? ";
            for (;;) {
                for (size_t i = 0; i < values.n; i++)
                    printf("%zu) %s\n", i + 1, values.v[i]);
                fputs(prompt, stderr);
                fflush(stderr);
                ssize_t length = getline(&line, &capacity, stdin);
                if (length < 0) {
                    result = 1;
                    break;
                }
                trim_newline(line);
                if (setenv("REPLY", line, 1) < 0) {
                    result = 1;
                    break;
                }
                char *endptr = NULL;
                long choice = strtol(line, &endptr, 10);
                const char *selected = "";
                if (*line && endptr && !*endptr && choice > 0 && (size_t)choice <= values.n)
                    selected = values.v[choice - 1];
                if (readonly_contains(a->name)) {
                    fprintf(stderr, "winksh: %s: readonly variable\n", a->name);
                    result = 1;
                    break;
                }
                if (setenv(a->name, selected, 1) < 0) {
                    result = 1;
                    break;
                }
                loop_break = 0;
                loop_continue = 0;
                result = run_ast(a->right, child_context);
                if (loop_break) { loop_break--; break; }
                if (loop_continue) {
                    loop_continue--;
                    if (loop_continue) break;
                    continue;
                }
                if (function_return_pending || source_return_pending || (should_exit && !child_context)) break;
            }
            free(line);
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
                fflush(NULL);
                pid_t pid = fork();
                if (pid < 0) { perror("winksh: fork"); return 1; }
                if (pid == 0) {
                    setpgid(0, 0);
                    signal(SIGINT, SIG_DFL); signal(SIGQUIT, SIG_DFL); signal(SIGTSTP, SIG_DFL);
                    if (apply_redirections(a->redirs) < 0) _exit(1);
                    int child_status = run_ast(a->left, 1);
                    fflush(NULL);
                    _exit(child_status & 255);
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
                fflush(NULL);
                pid_t nested = fork();
                if (nested < 0) return 1;
                if (nested == 0) {
                    setpgid(0, 0);
                    int child_status = run_ast(a->left, 1);
                    fflush(NULL);
                    _exit(child_status & 255);
                }
                setpgid(nested, nested);
                last_background = nested;
                last_status = 0;
                return 0;
            }
            {
                fflush(NULL);
                pid_t pid = fork();
                if (pid < 0) { perror("winksh: fork"); return 1; }
                if (pid == 0) {
                    setpgid(0, 0);
                    signal(SIGINT, SIG_IGN);
                    signal(SIGQUIT, SIG_IGN);
                    int child_status = run_ast(a->left, 1);
                    fflush(NULL);
                    _exit(child_status & 255);
                }
                setpgid(pid, pid);
                int id = job_add(pid, "background command", 1);
                last_background = pid;
                if (interactive_shell) printf("[%d] %ld\n", id, (long)pid);
                last_status = 0;
                return 0;
            }
    }
    return result;
}

static void run_pending_traps(void)
{
    if (trap_running)
        return;
    trap_running = 1;
    int saved_status = last_status;
    for (int sig = 1; sig < NSIG; sig++) {
        if (!signal_trap_pending[sig])
            continue;
        signal_trap_pending[sig] = 0;
        if (signal_trap_commands[sig] && *signal_trap_commands[sig])
            execute_text(signal_trap_commands[sig]);
    }
    last_status = saved_status;
    trap_running = 0;
}

static int execute_text(const char *line)
{
    parse_error = 0;
    Ast *a = parse_text(line);
    if (!a) return parse_error ? 2 : last_status;
    int result = run_ast(a, 0);
    ast_free(a);
    last_status = result;
    run_pending_traps();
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
        if (t->type == TK_SEMI || t->type == TK_DSEMI || t->type == TK_AND || t->type == TK_OR || t->type == TK_PIPE || t->type == TK_AMP) {
            command_start = 1;
            continue;
        }
        if (t->type != TK_WORD) { command_start = 0; continue; }
        if (!strcmp(t->text, "{")) depth++;
        else if (!strcmp(t->text, "}")) depth--;
        else if (command_start) {
            if (!strcmp(t->text, "if") || !strcmp(t->text, "for") || !strcmp(t->text, "select") || !strcmp(t->text, "while") || !strcmp(t->text, "until") || !strcmp(t->text, "case")) depth++;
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
    process_substitution_cleanup();
    for (size_t i = 0; i < history_count; i++) free(history[i]);
    for (int i = 0; i < job_count; i++) free(jobs[i].command);
    for (int i = 0; i < directory_depth; i++) free(directory_stack[i]);
    for (int i = 0; i < positional_count; i++) free(positional[i]);
    for (size_t i = 0; i < alias_count; i++) {
        free(aliases[i].name);
        free(aliases[i].value);
    }
    for (size_t i = 0; i < readonly_count; i++) free(readonly_variables[i]);
    for (size_t i = 0; i < function_count; i++) {
        free(functions[i].name);
        ast_free(functions[i].body);
    }
    for (size_t i = 0; i < array_count; i++) {
        free(arrays[i].name);
        array_clear_items(&arrays[i]);
    }
    for (int i = 1; i < NSIG; i++) free(signal_trap_commands[i]);
    free(exit_trap_command);
    free(positional);
    free(script_name);
    command_hash_clear();
    free(command_hash_path);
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
    if (exit_trap_command && !exit_trap_running) {
        char *command_text = xstrdup(exit_trap_command);
        exit_trap_running = 1;
        free(exit_trap_command);
        exit_trap_command = NULL;
        execute_text(command_text);
        free(command_text);
    }
    cleanup_shell();
    return result & 255;
}