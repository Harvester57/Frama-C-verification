/* PART-03 (GitHub #70, non-termination): //@ split \cases; before while(1); */
void main(void) {
    //@ split \cases;
    while (1);
}
