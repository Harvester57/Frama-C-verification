/*@ assigns *p; */
void f(int *p){ int *q=p; *p=1; *q=2;
  //@ assert A: *p==1;
}
