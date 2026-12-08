/* Issue 241: a conclusion-level conditional with P(0) as condition is
   accepted as an inductive case. */
/*@ inductive P(integer x) {
      case c: \forall integer x; P(0) ? P(1) : P(0);
    }
*/
void main(void) {}
