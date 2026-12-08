#include <stdio.h>
int x,y;
void f(int ***p,int ***q,int n){ int i=0; int ***p3=p; int ***q3=q; **p3=**q3; while(i<n){ i++; } }
int main(void){ int *pa=&y,*pb=&x; int **a=&pa,**b=&pb; f(&a,&b,1); printf("%d\n",pa==pb); return 0; }
