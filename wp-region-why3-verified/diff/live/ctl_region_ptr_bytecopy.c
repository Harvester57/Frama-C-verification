int x,y;
int main(void){int *a=&x,*b=&y; b=a; x=1; *b=2;
  //@ assert A: x==1;
  return 0;}
