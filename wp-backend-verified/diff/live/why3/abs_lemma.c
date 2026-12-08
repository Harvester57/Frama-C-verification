/*@ lemma M: \abs(-3) == 3 && \abs(-2.5) == 2.5; */
/*@ assigns \nothing; ensures \result == a + 1; */
int inc(int a) { return a + 1; }
