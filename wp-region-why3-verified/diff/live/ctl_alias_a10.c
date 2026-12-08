struct I{int *g;}; struct O{struct I in;} o; int x;
int main(void){ struct I *pi=&o.in; pi->g=&x; int *r=o.in.g; return r==&x; }
