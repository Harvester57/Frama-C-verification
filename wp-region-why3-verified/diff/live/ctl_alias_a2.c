struct S{int *f;}; int x; struct S a[2];
int main(void){ struct S *q=a; q->f=&x; return 0; }
