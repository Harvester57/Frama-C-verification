/* Control for issue 239: a single prototype keeps its frees clause. */
/*@ requires p != \null;
    assigns \nothing;
    frees p; */
void f(int *p);
