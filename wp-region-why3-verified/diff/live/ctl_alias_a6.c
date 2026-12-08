struct U{int *p; int *q;}; int x;
int main(void){ struct U u; u.p=&x; int *r=u.p; return r==&x; }
