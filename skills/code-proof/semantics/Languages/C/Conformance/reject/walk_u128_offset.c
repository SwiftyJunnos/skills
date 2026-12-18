// expect-reject: unsigned __int128 index of a walked pointer
// &a[k] with an unsigned __int128 k for a walked pointer.
static int first(const int *p) { return p[0]; }
int f(unsigned long lo) { int a[2] = {1, 2}; unsigned __int128 k = lo; return first(&a[k]); }
