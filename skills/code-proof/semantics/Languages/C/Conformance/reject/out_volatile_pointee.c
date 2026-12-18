// expect-reject: only T * and const T *
void set(volatile int *p) { *p = 1; }
int f(int a) { set(&a); return a; }
