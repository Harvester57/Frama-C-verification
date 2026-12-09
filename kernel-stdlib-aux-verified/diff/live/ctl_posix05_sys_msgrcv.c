#include <sys/msg.h>

struct mymsg {
  long mtype;
  char mtext[16];
};

int main(void) {
  struct mymsg r;
  r.mtype = 0;
  r.mtext[0] = 'A';
  ssize_t n = msgrcv(0, &r, 0, 0, 0);
  /*@ assert ctl_msgrcv_ret: n >= -1 || n < -1; */
  return 0;
}
