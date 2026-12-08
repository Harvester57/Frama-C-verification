struct S{int a;int b;} s;
int main(void){ struct S *p=&s; p->a=1;
  //@ assert A: \separated(&s.a, &s);
  return 0;}
