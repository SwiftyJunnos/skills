// expect-reject: used other than as *p, p->m or an argument
// The row pointer copied to another pointer local.
static const int t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { const int *ip = t[i]; const int *jp = ip; return jp[0]; }
