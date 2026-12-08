char t[4];
/*@ assigns t[0..1]; */ void g(void);
void f(void){ char *p=t; p[0]=5; g();
  //@ assert A: t[0]==5;
}
