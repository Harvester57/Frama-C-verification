/* Part A ground truth for KernelStdlibAux_core (Stage 47): UB-free C99 +
 * POSIX.1-2008 facts across all 6 families, one deterministic fact per line
 * (replayed by diff_probe_extracted.ml):
 *   Family 1 (variadic):  VAR_SCANSET, VAR_SCAN_4C, VAR_SCAN_1C, VAR_MUTFMT,
 *                         VAR_NEGPREC, VAR_SCAN_FAIL, VAR_VASTART_PROMO,
 *                         VAR_ZD_SIGNED, VAR_FUNPTR_SSCANF, VAR_SWPRINTF_WCHAR
 *   Family 2 (analysis):  ANA_VLA_SWITCH_DEF, ANA_VLA_SWITCH_CASE,
 *                         ANA_SEQ_CTRL, ANA_BITFIELD_VOL, ANA_STRUCT_PAD,
 *                         ANA_CYCLIC_CG, ANA_LOGIC_DEPS
 *   Family 3 (printing):  PRINT_DANGLING_ELSE, PRINT_DIV_REAL_INT,
 *                         PRINT_C_ESCAPES, PRINT_INT_LITS, PRINT_FLOAT_LITS
 *   Family 4 (libc core): LIBC_CORE_MEMSET_MEMCHR, LIBC_CORE_UNGETC_FTELL,
 *                         LIBC_CORE_STRNCPY_STRNCAT, LIBC_CORE_STRTO,
 *                         LIBC_CORE_NRAND48_STRERROR, LIBC_CORE_STRCASECMP,
 *                         LIBC_CORE_ISBLANK, LIBC_CORE_IMAXDIV,
 *                         LIBC_CORE_SCANF_PCT
 *   Family 5 (libc math/fenv/atomic):
 *                         LIBC_MATH_FREXP_NEG, LIBC_MATH_FREXP_POS,
 *                         LIBC_MATH_FMOD, LIBC_MATH_SQRTF2, LIBC_MATH_SQRT2,
 *                         LIBC_MATH_SQRT4, LIBC_MATH_ERRNO_POWF,
 *                         LIBC_MATH_FINITE_DBLMAX, LIBC_FENV_DFL,
 *                         LIBC_ATOMIC_LOAD_SIGNED
 *   Family 6 (libc POSIX):
 *                         LIBC_POSIX_STRFTIME, LIBC_POSIX_CLOCK,
 *                         LIBC_POSIX_CTIME_R, LIBC_POSIX_DUP,
 *                         LIBC_POSIX_RECV_TRUNC, LIBC_POSIX_GETSOCKNAME,
 *                         LIBC_POSIX_MSGRCV, LIBC_POSIX_WAITPID
 *
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror -lm)
 * plus gcc ASan+UBSan (-O1 -g -fsanitize=address,undefined
 * -fno-sanitize-recover=all -lm); all 5 outputs must be byte-identical with
 * zero warnings and zero sanitizer errors.
 */
#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <netinet/in.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/ipc.h>
#include <sys/msg.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>

static uint32_t f32_bits(float f) {
  uint32_t u = 0;
  memcpy(&u, &f, sizeof u);
  return u;
}

static uint64_t f64_bits(double d) {
  uint64_t u = 0;
  memcpy(&u, &d, sizeof u);
  return u;
}

/* ---- Family 1 helpers: variadic ---- */

static char g_mut_fmt1[10] = "abcd";
static char g_mut_fmt2[10] = "abcd";

static void var_promo_helper(int count, int *out_sc, int *out_uc,
                             uint64_t *out_dbits, ...) {
  va_list ap;
  va_start(ap, out_dbits);
  if (count >= 3) {
    *out_sc = va_arg(ap, int);
    *out_uc = va_arg(ap, int);
    double d = va_arg(ap, double);
    *out_dbits = f64_bits(d);
  }
  va_end(ap);
}

static void emit_variadic(void) {
  char buf1[8] = "ZZZZZZZ";
  char buf2[8] = "ZZZZZZZ";
  char buf3[8] = "ZZZZZZZ";
  int r1 = sscanf("hello", "%[a-z]", buf1);
  int r2 = sscanf("hello", "%4c", buf2);
  int r3 = sscanf("hello", "%c", buf3);
  printf("VAR_SCANSET %d %c %c %d\n", r1, buf1[0], buf1[1], (int)buf1[5]);
  printf("VAR_SCAN_4C %d %c %c %c\n", r2, buf2[0], buf2[1], buf2[3]);
  printf("VAR_SCAN_1C %d %c %c\n", r3, buf3[0], buf3[1]);

  int mx = 1;
  int mn = 0;
  char mout[16];
  g_mut_fmt1[0] = '%';
  g_mut_fmt1[1] = 'd';
  g_mut_fmt1[2] = '\0';
  int mr1 = sscanf("42", g_mut_fmt1, &mx);
  g_mut_fmt2[2] = '%';
  g_mut_fmt2[3] = 'n';
  g_mut_fmt2[4] = '\0';
  int mr2 = snprintf(mout, sizeof mout, g_mut_fmt2, &mn);
  printf("VAR_MUTFMT %d %d %d %d\n", mr1, mx, mr2, mn);

  char pout[16];
  int neg_n = snprintf(pout, sizeof pout, "%.*s", -1, "hello");
  int zero_n = snprintf(pout, sizeof pout, "%.*s", 0, "hello");
  printf("VAR_NEGPREC %d %d\n", neg_n, zero_n);

  int sentinel = 77;
  int sf = sscanf("abc", "%d", &sentinel);
  printf("VAR_SCAN_FAIL %d %d\n", sf, sentinel);

  signed char sc = -5;
  unsigned char uc = 65;
  float fv = 2.0f;
  int p_sc = 0, p_uc = 0;
  uint64_t p_dbits = 0;
  var_promo_helper(3, &p_sc, &p_uc, &p_dbits, sc, uc, fv);
  printf("VAR_VASTART_PROMO %d %d %016llx\n", p_sc, p_uc,
         (unsigned long long)p_dbits);

  ssize_t ss1 = 1;
  ssize_t ss2 = 1;
  int zr1 = sscanf("42", "%zd", &ss1);
  int zr2 = sscanf("-7", "%zd", &ss2);
  printf("VAR_ZD_SIGNED %d %lld %lld\n", zr1 && zr2, (long long)ss1,
         (long long)ss2);

  int fpx = 1;
  int (*fp)(const char *, const char *, ...) = sscanf;
  int fpr = fp("42", "%d", &fpx);
  printf("VAR_FUNPTR_SSCANF %d %d\n", fpr, fpx);

  wchar_t wout[16];
  int wr = swprintf(wout, 16, L"\x100");
  printf("VAR_SWPRINTF_WCHAR %d %d\n", wr, (int)wout[0]);
}

/* ---- Family 2 helpers: analysis ---- */

static int ana_vla_switch_def(int n, int x) {
  int r = 0;
  {
    int vla[n];
    vla[0] = 42;
    switch (x) {
      case 1:
        r = vla[0];
        break;
      default:
        goto out;
    }
    r += 1;
  }
out:
  return r;
}

static int ana_vla_switch_case(int n, int x) {
  int r = 0;
  {
    int vla[n];
    vla[0] = 42;
    switch (x) {
      case 1:
        goto out;
      default:
        r = vla[0];
        break;
    }
  }
out:
  return r;
}

struct ana_seq_s {
  int x;
  int y;
};

struct ana_bf_vol {
  unsigned char a : 3;
  volatile unsigned char v : 5;
  int extra;
};

struct ana_pad_s {
  char a;
  union {
    int x;
    char c[4];
  } u;
};

static int cg_a(int n);
static int cg_b(int n);
static int cg_c(int n);

static int cg_a(int n) { return (n > 0) ? 1 + cg_b(n - 1) : 0; }
static int cg_b(int n) { return (n > 0) ? 1 + cg_c(n - 1) : 0; }
static int cg_c(int n) { return (n > 0) ? 1 + cg_a(n - 1) : 0; }

static int g_logic_dep = 0;

static void emit_analysis(void) {
  printf("ANA_VLA_SWITCH_DEF %d\n", ana_vla_switch_def(4, 0));
  printf("ANA_VLA_SWITCH_CASE %d\n", ana_vla_switch_case(4, 1));

  struct ana_seq_s s = {0, 0};
  int *sp = &s.x;
  int a = (s.x = 1);
  int b = (*sp = 2);
  printf("ANA_SEQ_CTRL %d %d\n", a + b, s.x);

  struct ana_bf_vol bv;
  memset(&bv, 0, sizeof bv);
  volatile unsigned char *bp = (volatile unsigned char *)&bv;
  *bp = 0;
  unsigned char br = *bp;
  printf("ANA_BITFIELD_VOL %u %u %u\n", (unsigned)br,
         (unsigned)offsetof(struct ana_bf_vol, extra),
         (unsigned)sizeof(struct ana_bf_vol));

  printf("ANA_STRUCT_PAD %u %u\n", (unsigned)offsetof(struct ana_pad_s, u),
         (unsigned)sizeof(struct ana_pad_s));

  printf("ANA_CYCLIC_CG %d\n", cg_a(3));

  g_logic_dep = 42;
  int *gp = &g_logic_dep;
  int *hp = (int *)malloc(sizeof(int));
  int hp_ok = 0;
  if (hp != NULL) {
    *hp = 1;
    hp_ok = (*hp == 1);
    free(hp);
  }
  printf("ANA_LOGIC_DEPS %d %d\n", *gp, hp_ok);
}

/* ---- Family 3 helpers: printing ---- */

static int print_classify_dangling(int a, int n, int d) {
  int x = 0;
  if (a) {
    while (n > 0)
      if (d) break;
  } else {
    x = 2;
  }
  return x;
}

static void emit_printing(void) {
  printf("PRINT_DANGLING_ELSE %d %d %d %d\n",
         print_classify_dangling(0, 0, 0), print_classify_dangling(0, 1, 0),
         print_classify_dangling(1, 0, 0), print_classify_dangling(1, 1, 1));

  volatile int va = 3, vb = 2;
  double rdiv = ((double)va) / vb;
  int idiv = va / vb;
  printf("PRINT_DIV_REAL_INT %016llx %d\n",
         (unsigned long long)f64_bits(rdiv), idiv);

  const unsigned char hex_escs[2] = {(unsigned char)'\x0b',
                                     (unsigned char)'\x1b'};
  const unsigned char oct_escs[2] = {(unsigned char)'\011',
                                     (unsigned char)'\027'};
  const unsigned char ctl_escs[2] = {(unsigned char)'\x07',
                                     (unsigned char)'\x09'};
  printf("PRINT_C_ESCAPES %u %u %u %u %u %u\n", (unsigned)hex_escs[0],
         (unsigned)hex_escs[1], (unsigned)oct_escs[0], (unsigned)oct_escs[1],
         (unsigned)ctl_escs[0], (unsigned)ctl_escs[1]);

  printf("PRINT_INT_LITS %d %d %d %d %u\n", 42, 077, 0xff, 0x7fffffff,
         0xffffffffU);

  printf("PRINT_FLOAT_LITS %016llx %08x %016llx\n",
         (unsigned long long)f64_bits(1.0), (unsigned)f32_bits(0.25f),
         (unsigned long long)f64_bits(0x1.fp+2));
}

/* ---- Family 4 helpers: libc core ---- */

static void emit_libc_core(void) {
  char mbuf[4] = {0, 0, 0, 0};
  memset(mbuf, 0xFF, 4);
  void *mp = memchr(mbuf, 0xFF, 4);
  printf("LIBC_CORE_MEMSET_MEMCHR %u %d\n", (unsigned)(unsigned char)mbuf[0],
         mp == (void *)mbuf ? 0 : -1);

  FILE *fp = tmpfile();
  int ug = -1;
  long pos_ok = 0;
  int err_ok = 0;
  if (fp != NULL) {
    errno = 0;
    ug = ungetc(0x141, fp);
    long p = ftell(fp);
    pos_ok = (p >= 0) ? 1 : 0;
    err_ok = (errno == 0) ? 1 : 0;
    fclose(fp);
  }
  printf("LIBC_CORE_UNGETC_FTELL %d %ld %d\n", ug, pos_ok, err_ok);

  char nsrc[4] = {'a', 'b', 'c', 'd'};
  volatile size_t vn = 4;
  char ndst[12] = "hi";
  strncat(ndst, nsrc, vn);
  char cpy[5];
  strncpy(cpy, nsrc, vn);
  cpy[4] = '\0';
  printf("LIBC_CORE_STRNCPY_STRNCAT %u %u\n", (unsigned)strlen(cpy),
         (unsigned)strlen(ndst));

  char *end1 = NULL;
  errno = 0;
  volatile double ovf = strtod("1e500", &end1);
  int ovf_erange = (isinf(ovf) && errno == ERANGE) ? 1 : 0;
  const char *bad = "abc";
  char *end2 = NULL;
  errno = 0;
  long lv = strtol(bad, &end2, 10);
  int no_conv_ok = (lv == 0 && end2 == bad && errno == 0) ? 1 : 0;
  printf("LIBC_CORE_STRTO %d %d\n", ovf_erange, no_conv_ok);

  unsigned short seed48[3] = {1, 2, 3};
  (void)nrand48(seed48);
  int s48_changed = (seed48[0] != 1 || seed48[1] != 2 || seed48[2] != 3);
  char e1[64], e2[64];
  strncpy(e1, strerror(ENOENT), sizeof(e1) - 1);
  e1[sizeof(e1) - 1] = '\0';
  strncpy(e2, strerror(EINVAL), sizeof(e2) - 1);
  e2[sizeof(e2) - 1] = '\0';
  int err_diff = (strcmp(e1, e2) != 0);
  printf("LIBC_CORE_NRAND48_STRERROR %d %d\n", s48_changed, err_diff);

  int c1 = strcasecmp("a", "b");
  int c2 = strcasecmp("b", "a");
  int c3 = strcasecmp("AbC", "aBc");
  printf("LIBC_CORE_STRCASECMP %d %d %d\n", c1 < 0 ? -1 : 1, c2 > 0 ? 1 : -1,
         c3 == 0 ? 0 : 1);

  printf("LIBC_CORE_ISBLANK %d %d %d %d\n", isblank(' ') != 0,
         isblank('\t') != 0, isblank('\n') != 0, isblank('\r') != 0);

  imaxdiv_t d0 = imaxdiv(0, -1);
  imaxdiv_t d1 = imaxdiv(7, -2);
  printf("LIBC_CORE_IMAXDIV %lld %lld %lld %lld\n", (long long)d0.quot,
         (long long)d0.rem, (long long)d1.quot, (long long)d1.rem);

  int sx = 0, sy = 0;
  float sfv = 0.0f;
  int sr1 = sscanf("% 42", "%% %d", &sx);
  int sr2 = sscanf("10 99", "%*d %d", &sy);
  int sr3 = sscanf("1.5", "%f", &sfv);
  printf("LIBC_CORE_SCANF_PCT %d %d %d %d %d %08x\n", sr1, sx, sr2, sy, sr3,
         (unsigned)f32_bits(sfv));
}

/* ---- Family 5 helpers: libc math, fenv, atomic ---- */

static void emit_libc_math_fenv_atomic(void) {
  int e1 = 0, e2 = 0;
  double fr1 = frexp(-2.0, &e1);
  double fr2 = frexp(2.0, &e2);
  printf("LIBC_MATH_FREXP_NEG %016llx %d\n",
         (unsigned long long)f64_bits(fr1), e1);
  printf("LIBC_MATH_FREXP_POS %016llx %d\n",
         (unsigned long long)f64_bits(fr2), e2);

  volatile double vn = NAN;
  volatile double vi = INFINITY;
  errno = 0;
  double fm1 = fmod(vn, 0.0);
  int fm1_err = errno;
  errno = 0;
  double fm2 = fmod(vi, vn);
  int fm2_err = errno;
  errno = 0;
  double fm3 = fmod(5.0, 2.0);
  printf("LIBC_MATH_FMOD %d %d %d %d %016llx\n", isnan(fm1) != 0, fm1_err,
         isnan(fm2) != 0, fm2_err, (unsigned long long)f64_bits(fm3));

  volatile float f2 = 2.0f;
  volatile double d2 = 2.0;
  volatile double d4 = 4.0;
  printf("LIBC_MATH_SQRTF2 %08x\n", (unsigned)f32_bits(sqrtf(f2)));
  printf("LIBC_MATH_SQRT2 %016llx\n", (unsigned long long)f64_bits(sqrt(d2)));
  printf("LIBC_MATH_SQRT4 %016llx\n", (unsigned long long)f64_bits(sqrt(d4)));

  volatile double dy = 0x1p-1074, dx = 2.0;
  volatile float fx = -0x1.9fe368p6f, px = 10.0f, py = 40.0f;
  errno = 0;
  double ar = atan2(dy, dx);
  int a_ok = (ar == 0.0 && errno == ERANGE);
  errno = 0;
  float er = expf(fx);
  int e_ok = (er > 0.0f && errno == ERANGE);
  errno = 0;
  float pr = powf(px, py);
  int p_ok = (isinf(pr) && errno == ERANGE);
  printf("LIBC_MATH_ERRNO_POWF %d %d %d\n", a_ok, e_ok, p_ok);

  printf("LIBC_MATH_FINITE_DBLMAX %d %d %u %d\n", isfinite(DBL_MAX) != 0,
         isfinite(1.0) != 0, (unsigned)sizeof(FLT_MAX), DBL_MANT_DIG);

  int fdfl = fesetenv(FE_DFL_ENV);
  int fupd = feupdateenv(FE_DFL_ENV);
  int ft0 = fetestexcept(0);
  (void)feraiseexcept(FE_DIVBYZERO);
  int fdbz = (fetestexcept(FE_DIVBYZERO) != 0);
  int fovf = (fetestexcept(FE_OVERFLOW) != 0);
  (void)fesetenv(FE_DFL_ENV);
  printf("LIBC_FENV_DFL %d %d %d %d %d\n", fdfl, fupd, ft0, fdbz, fovf);

  int neg = -1;
  int loaded = __atomic_load_n(&neg, __ATOMIC_SEQ_CST);
  int arr[2] = {10, 20};
  int *ap = arr;
  __atomic_store_n(ap++, 99, __ATOMIC_SEQ_CST);
  printf("LIBC_ATOMIC_LOAD_SIGNED %d %d %d %d %d\n", loaded < 0, loaded,
         ap == &arr[1], arr[0], arr[1]);
}

/* ---- Family 6 helpers: libc POSIX ---- */

struct ksa_msgbuf {
  long mtype;
  char mtext[16];
};

static void emit_libc_posix(void) {
  struct tm t;
  memset(&t, 0, sizeof t);
  t.tm_year = 120;
  t.tm_mday = 1;
  char tbuf[16] = {0};
  size_t n0 = strftime(tbuf, 0, "%Y", &t);
  size_t n1 = strftime(tbuf, sizeof tbuf, "%Y", &t);
  printf("LIBC_POSIX_STRFTIME %u %u %s\n", (unsigned)n0, (unsigned)n1, tbuf);

  struct timespec ts;
  int cr1 = clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
  errno = 0;
  int cr2 = clock_gettime((clockid_t)9999, &ts);
  int cr2_einval = (cr2 == -1 && errno == EINVAL);
  printf("LIBC_POSIX_CLOCK %d %d %d\n", cr1, cr2, cr2_einval);

  setenv("TZ", "UTC", 1);
  tzset();
  time_t epoch0 = 0;
  char cbuf[32];
  memset(cbuf, 'A', sizeof cbuf);
  char *cres = ctime_r(&epoch0, cbuf);
  printf("LIBC_POSIX_CTIME_R %d %u\n", cres != NULL,
         (unsigned)(unsigned char)cbuf[1]);

  int pfd[2];
  int dup_lower = 0;
  if (pipe(pfd) == 0) {
    int low = pfd[0];
    int high = pfd[1];
    close(low);
    int d = dup(high);
    dup_lower = (d >= 0 && d < high);
    if (d >= 0) close(d);
    close(high);
  }
  printf("LIBC_POSIX_DUP %d\n", dup_lower);

  int sv[2];
  ssize_t rm_n = -1;
  ssize_t rt_n = -1;
  if (socketpair(AF_UNIX, SOCK_DGRAM, 0, sv) == 0) {
    const char *msg10 = "0123456789";
    (void)send(sv[0], msg10, 10, 0);
    char rbuf1[16];
    struct iovec iov;
    iov.iov_base = rbuf1;
    iov.iov_len = sizeof rbuf1;
    struct msghdr mh;
    memset(&mh, 0, sizeof mh);
    mh.msg_iov = &iov;
    mh.msg_iovlen = 1;
    rm_n = recvmsg(sv[1], &mh, 0);

    const char *msg20 = "0123456789abcdefghij";
    (void)send(sv[0], msg20, 20, 0);
    char rbuf2[4];
    rt_n = recv(sv[1], rbuf2, sizeof rbuf2, MSG_TRUNC);
    close(sv[0]);
    close(sv[1]);
  }
  printf("LIBC_POSIX_RECV_TRUNC %lld %lld\n", (long long)rm_n, (long long)rt_n);

  int sfd = socket(AF_INET, SOCK_DGRAM, 0);
  int gsn_r = -1;
  socklen_t gsn_len = 4;
  if (sfd >= 0) {
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = 0;
    if (bind(sfd, (struct sockaddr *)&sa, sizeof sa) == 0) {
      struct sockaddr_in out;
      memset(&out, 0, sizeof out);
      gsn_r = getsockname(sfd, (struct sockaddr *)&out, &gsn_len);
    }
    close(sfd);
  }
  printf("LIBC_POSIX_GETSOCKNAME %d %u\n", gsn_r, (unsigned)gsn_len);

  ssize_t mn = -1;
  long mtype = 0;
  unsigned char m0 = 0;
  int qid = msgget(IPC_PRIVATE, IPC_CREAT | 0600);
  if (qid >= 0) {
    struct ksa_msgbuf s;
    s.mtype = 7;
    memcpy(s.mtext, "XYZW", 4);
    if (msgsnd(qid, &s, 4, 0) == 0) {
      struct ksa_msgbuf r;
      memset(&r, 'A', sizeof r);
      mn = msgrcv(qid, &r, 4, 0, 0);
      mtype = r.mtype;
      m0 = (unsigned char)r.mtext[0];
    }
    msgctl(qid, IPC_RMID, NULL);
  }
  printf("LIBC_POSIX_MSGRCV %lld %ld %u\n", (long long)mn, mtype, (unsigned)m0);

  int wpipe[2];
  int w_nohang = -1;
  int w_exited = 0;
  int w_code = -1;
  if (pipe(wpipe) == 0) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      close(wpipe[1]);
      char ch = 0;
      ssize_t rr = read(wpipe[0], &ch, 1);
      (void)rr;
      close(wpipe[0]);
      _exit(0);
    } else if (pid > 0) {
      close(wpipe[0]);
      int st = 0;
      pid_t r0 = waitpid(pid, &st, WNOHANG);
      w_nohang = (r0 == 0) ? 0 : -1;
      char go = 'G';
      ssize_t wr = write(wpipe[1], &go, 1);
      (void)wr;
      close(wpipe[1]);
      pid_t r1 = waitpid(pid, &st, 0);
      if (r1 == pid && WIFEXITED(st)) {
        w_exited = 1;
        w_code = WEXITSTATUS(st);
      }
    } else {
      close(wpipe[0]);
      close(wpipe[1]);
    }
  }
  printf("LIBC_POSIX_WAITPID %d %d %d\n", w_nohang, w_exited, w_code);
}

int main(void) {
  emit_variadic();
  emit_analysis();
  emit_printing();
  emit_libc_core();
  emit_libc_math_fenv_atomic();
  emit_libc_posix();
  return 0;
}
