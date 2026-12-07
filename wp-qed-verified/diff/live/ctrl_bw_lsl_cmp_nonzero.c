/* Control: for strictly positive a > 0, (a << 1) <= (a << 2) is valid. */
/*@ requires 1 <= a <= 1000;
    ensures (a << 1) <= (a << 2);
*/
int f(int a) {
    return a;
}
