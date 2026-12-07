/* Control: direct field access on struct O1 preserves o1.c == 7. */
struct Inner { int a; char b; };
struct O1 { struct Inner in1; char c; };
/*@ ensures \result == 7; */
char f(void) {
    struct O1 o1;
    o1.in1.a = 1;
    o1.in1.b = 2;
    o1.c = 7;
    return o1.c;
}
