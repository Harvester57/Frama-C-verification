struct S{char a; char b;} arr[2];
int main(void){ arr[0].a=1; arr[1].a=2; arr[1]=arr[0];
  //@ assert A: arr[1].a==1;
  //@ assert B: arr[1].a==2;
  return 0;}
