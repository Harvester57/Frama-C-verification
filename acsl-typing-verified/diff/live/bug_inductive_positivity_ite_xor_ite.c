/* Issue 241: the positivity check accepts P(y) in the condition of a
   predicate conditional, which is a negative occurrence. */
/*@ inductive P(integer x) {
      case c: \forall integer y; (P(y) ? \false : \true) ==> P(y);
    }
*/
void main(void) {}
