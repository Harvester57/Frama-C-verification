#!/bin/bash
# #179: f of 194-wp-memtyped-memloader-memaddr-soundness-intofaddr.c, built for i386 with gcc and
# clang. The image has no 32-bit libc, so d179_freestanding.c links without it and writes its result
# with the write and exit system calls: f()=0, f()=4294967296 or f()=other, exit status 0, 1 or 2.
# plain: the flags of the session of 2026-12-13 (run.sh); ubsan-trap: UBSan in trap mode, which needs
# no runtime library (run2.sh). ASan and MSan need a runtime and do not run here.
# Each line gives the ELF class (1 = 32-bit) and machine (3 = i386) of the binary that ran.
set -u
for cc in gcc clang; do
  for mode in plain ubsan-trap; do
    if [ "$mode" = plain ]; then
      flags="-m32 -O0 -w"
    elif [ "$cc" = gcc ]; then
      flags="-m32 -O0 -g -fno-omit-frame-pointer -w -fsanitize=undefined,float-cast-overflow -fsanitize-trap=all -fno-sanitize-recover=all"
    else
      flags="-m32 -O0 -g -fno-omit-frame-pointer -w -fsanitize=undefined -fsanitize-trap=all -fno-sanitize-recover=all"
    fi
    exe=./fs32-$cc-$mode
    if $cc $flags -ffreestanding -fno-pie -no-pie -nostdlib -static -fno-stack-protector \
        -o "$exe" d179_freestanding.c; then
      class=$(od -A n -t u1 -j 4 -N 1 "$exe" | tr -d ' ')
      machine=$(od -A n -t u2 -j 18 -N 2 "$exe" | tr -d ' ')
      out=$("$exe")
      rc=$?
      echo "$cc $mode: elf_class=$class e_machine=$machine $out rc=$rc"
    else
      echo "$cc $mode: build failed"
    fi
  done
done
