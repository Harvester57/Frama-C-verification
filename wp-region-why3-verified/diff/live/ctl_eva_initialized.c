volatile int v = 0;
int main(void){ int x; if (v) x=1; else x=2;
  //@ assert A: \initialized(&x);
  return 0;}
