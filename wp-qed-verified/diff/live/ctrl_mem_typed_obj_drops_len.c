/* Control: single-element \object_pointer(p) from \valid(p) is genuinely valid. */
/*@ requires \valid(p);
    ensures \object_pointer(p);
*/
void f(int *p) {
    *p = 1;
}
