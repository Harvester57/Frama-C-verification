char t[4];
/*@ assigns t[2..3]; */ void g(void);
void f(void){ char *p=t; p[2]=5; g();
  //@ assert A: t[2]==5;
}
