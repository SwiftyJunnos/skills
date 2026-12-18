// expect-reject: only T * returning an out-parameter
// A row returned as a pointer.
static const int t[2][3] = {{1,2,3},{4,5,6}};
static const int *row(int i) { return t[i]; }
int f(int i) { return row(i)[0]; }
