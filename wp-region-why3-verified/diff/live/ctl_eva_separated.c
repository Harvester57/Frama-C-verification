volatile int v; int x,y;
int main(void){ int *p = v ? &x : &y;
  //@ assert A: \separated(p,&y);
  return 0;}
