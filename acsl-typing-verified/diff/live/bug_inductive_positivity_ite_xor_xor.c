/* Issue 241: the positivity check accepts P(y) under ^^, which is not a
   positive occurrence. */
/*@ predicate Q(integer x);
    inductive P(integer x) {
      case c: \forall integer y; (P(y) ^^ Q(y)) ==> P(y);
    }
*/
void main(void) {}
