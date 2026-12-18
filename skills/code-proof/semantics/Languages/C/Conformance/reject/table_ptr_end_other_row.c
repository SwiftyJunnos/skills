// expect-reject: comparison or difference of pointers into different arrays
// An end pointer of one row compared with a pointer into another row.
static const int t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { const int *a = t[0]; const int *b = t[1]; const int *end = a + 2; return b[0] + (b < end) + i; }
