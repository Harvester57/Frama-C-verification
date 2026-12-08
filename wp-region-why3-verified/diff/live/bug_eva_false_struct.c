struct{int *f[8]; int *g;} s; int a[10];
int main(void){ s.f[1]=&a[0]; s.g=&a[5]; int *r=s.g;
  //@ assert A: \false;
  return *r;}
