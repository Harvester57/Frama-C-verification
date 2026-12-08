/* Issue 239: Logic_utils.is_same_behavior ignores b_allocation, so merging
   these two prototypes keeps the first default behavior and silently drops
   the frees clause of the second. */
/*@ requires p != \null;
    assigns \nothing; */
void f(int *p);

/*@ requires p != \null;
    assigns \nothing;
    frees p; */
void f(int *p);
