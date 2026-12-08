struct S{int a;int b;} s;
int main(void){ struct S *p=&s; p->a=1;
  //@ assert A: \separated(&s.a, &s.b);
  //@ assert B: \separated(&s.a, &s.a);
  return 0;}
