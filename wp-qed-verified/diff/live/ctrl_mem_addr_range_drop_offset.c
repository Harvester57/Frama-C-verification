/* Control: finite bounded range a + (5..9) is genuinely separated from a + 2. */
/*@ requires \valid(a + (0..9));
    ensures \separated(a + 2, a + (5..9));
*/
void f(int *a) {
}
