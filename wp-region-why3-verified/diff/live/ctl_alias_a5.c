struct S{int *f;}; int x;
int main(void){ struct S s1,s2; s1.f=&x; s2.f=s1.f; int *r=s2.f; return r==&x; }
