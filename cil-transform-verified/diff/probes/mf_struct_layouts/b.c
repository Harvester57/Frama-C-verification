struct S { char c; double d; int z; };
int fb(void){ struct S s = {3, 4.5, 6}; return s.c + (int)s.d + s.z + (int)sizeof(struct S); }
