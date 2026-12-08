enum E { C = 10, B = 20, A = 30 };
int fb(void){ enum E e = B; return (int)e + A; }
