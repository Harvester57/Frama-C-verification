int x;
/*@ logic integer nsw{L1,L2}(integer n) =
      n <= 0 ? \at(x,L1) + \at(x,L2) : nsw{L1,L2}(n-1);
*/
/*@ requires x == 1;
    assigns x;
    ensures nsw{Pre,Post}(1) == 3;
*/
void f(void) { x = 2; }