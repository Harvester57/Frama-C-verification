int *g; void f(int n){ if(n) f(n-1); }
int main(void){ f(2); return 0; }
