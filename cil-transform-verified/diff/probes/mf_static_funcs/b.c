static int h(int v){ return v * 100; }
int (*pb)(int) = h;
int gb(int v){ return h(v) + pb(2); }
