static int shared_s = 50;
extern int shared;
static int helper(void){ return shared_s + shared; }
int fb(void){ return helper(); }
