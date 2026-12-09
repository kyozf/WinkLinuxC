# WinkLinuxC

WinkLinuxC is a lightweight Linux distribution built around a custom C-based init system and shell.

## Features

- Custom WinkShell with integrated WinkFetch system information utility
- Custom C-based init system
- Alpine Linux userspace
- Linux kernel
- Limine bootloader
- x86_64 bootable ISO

## Current version

**1.0b** — Experimental development release.

## Building

The root `CMakeLists.txt` builds the C programs:

- `init` — system initialization, filesystem mounting, and shell startup.
- `winksh` — custom WinkLinuxC shell with integrated WinkFetch functionality.

Full ISO creation uses the project's separate build setup.

## Booting

Download the WinkLinuxC ISO from the [GitHub Releases](https://github.com/kyozf/WinkLinuxC/releases) page.

The current release targets x86_64 systems.

## Project status

WinkLinuxC is an experimental project and is under active development.