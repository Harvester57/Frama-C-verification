/* #177 variant: the address of the member c through the cast, in the logic
   only (no memory access). In C, offsetof(struct O2, c) is 5 and
   offsetof(struct O1, c) is 8 on x86_64. */
struct Inner { int a; char b; };
struct O1 { struct Inner in1; char c; };
struct O2 { int a; char b; char c; };
struct O1 o1g;

/*@ assigns \nothing;
    ensures addr_eq: (char *)&((struct O2 *)&o1g)->c == (char *)&o1g.c;
*/
void g(void) {}

/*@ assigns \nothing;
    ensures addr_ofs5: (char *)&((struct O2 *)&o1g)->c == (char *)&o1g + 5;
*/
void h(void) {}
