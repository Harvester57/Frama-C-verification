/* bug_special_float_negated_requires (#248): contract_special_float turns
   the removed NaN behavior into requires !(x > -10) || !(x < 0) instead
   of !(x < 0), so f(-20.0), which violates the requires of behavior nan,
   gets no alarm under the default -warn-special-float. */
/*@ assigns \result \from x;
    behavior nan: assumes x < 0; requires x > -10; ensures \is_NaN(\result);
    behavior ok: assumes x >= 0; ensures \result == x; */
double f(double x);
int main(void) {
  double r = f(-20.0);
  return r == 0.0;
}
