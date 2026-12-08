/* Control for issue 241: a negated recursive occurrence is rejected. */
/*@ inductive P(integer x) {
      case c: \forall integer y; !P(y) ==> P(y);
    }
*/
void main(void) {}
