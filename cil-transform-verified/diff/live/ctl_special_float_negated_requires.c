/* ctl_special_float_negated_requires (#248 control): the same source with
   -warn-special-float none, which keeps behavior nan; Eva reports the
   precondition invalid. */
/*@ assigns \result \from x;
    behavior nan: assumes x < 0; requires x > -10; ensures \is_NaN(\result);
    behavior ok: assumes x >= 0; ensures \result == x; */
double f(double x);
int main(void) {
  double r = f(-20.0);
  return r == 0.0;
}
