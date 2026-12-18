/* Standalone live reproducer for SUBDIV-01 (GitHub Issue #42):
   Subdivided_evaluation.Make.make_info_list (subdivided_evaluation.ml:704-707)
   does not filter volatile lvalues, so -eva-subdivide-non-linear 256
   unsoundly proves `v - v == 0` Valid and drops overflow/non-finite alarms. */
volatile unsigned char v_uc;
volatile int v_int;
volatile double v_dbl;
int g_vol_uc;
int g_vol_int;
double g_vol_dbl;
void main_volatile(void) {
    int r = (int)v_uc - (int)v_uc;
    /*@ assert r == 0; */
    g_vol_uc = r;
    g_vol_int = v_int - v_int;
    g_vol_dbl = v_dbl - v_dbl;
}
