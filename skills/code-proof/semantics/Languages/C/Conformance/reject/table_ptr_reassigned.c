// expect-reject: assignment to or of a pointer
// A row pointer re-pointed at another row.
static const int t[2][3] = {{1,2,3},{4,5,6}};
int f(int i) { const int *ip = t[i]; ip = t[1]; return ip[0]; }
