/* #179 fallback, used only if a hosted -m32 build fails: freestanding i386
   program (no libc), result reported through write(2) and the exit status:
   0 = f() == 0 (truncated), 1 = f() == 2^32, 2 = other. */
static unsigned long long f(void) {
  unsigned long long a = 4294967296ULL;
  void *p = (void *)a;
  return (unsigned long long)p;
}

static void sys_write(const char *s, int n) {
  int ret;
  __asm__ volatile("int $0x80" : "=a"(ret) : "a"(4), "b"(1), "c"(s), "d"(n) : "memory");
  (void)ret;
}

void _start(void) {
  unsigned long long r = f();
  int code = (r == 0ULL) ? 0 : (r == 4294967296ULL ? 1 : 2);
  if (code == 0) sys_write("f()=0\n", 6);
  else if (code == 1) sys_write("f()=4294967296\n", 15);
  else sys_write("f()=other\n", 10);
  __asm__ volatile("int $0x80" : : "a"(1), "b"(code));
  for (;;) {}
}
