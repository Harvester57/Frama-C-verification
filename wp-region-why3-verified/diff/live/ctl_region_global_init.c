int x; int *g;
int main(void){ g=&x; x=0; *g=1;
  //@ assert A: x==0;
  return 0;}
