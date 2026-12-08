/* Issue 241 (WP): the case accepted by the Frama-C typer is rejected
   downstream by Why3 as an ill-formed (non-positive) inductive. */
/*@ inductive P(integer x) {
      case c: \forall integer x; P(0) ? P(1) : P(0);
    }
*/
/*@ ensures P(1); */
void main(void) {}
