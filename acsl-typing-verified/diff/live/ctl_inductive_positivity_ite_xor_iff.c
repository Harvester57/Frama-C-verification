/* Control for issue 241: a recursive occurrence under <==> is rejected. */
/*@ predicate Q(integer x);
    inductive P(integer x) {
      case c: (P(0) <==> Q(0)) ==> P(0);
    }
*/
void main(void) {}
