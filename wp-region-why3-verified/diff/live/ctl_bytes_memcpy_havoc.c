/*@ assigns t[2..3]; */ void g(char *t);
void f(char *t){ t[2]=5; t[0]=4; g(t);
  //@ assert A: t[0]==4;
}
