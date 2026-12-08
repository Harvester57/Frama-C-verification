int a;
int main(void){ int *q=&a; *q=1; a=2;
  //@ assert A: *q==1;
  return 0;}
