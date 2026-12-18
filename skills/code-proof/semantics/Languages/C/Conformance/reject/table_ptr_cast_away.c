// expect-reject: cast to another pointer type
// A row pointer passed to a function writing through a cast-away const.
static const int t[2][3] = {{1,2,3},{4,5,6}};
static void w(const int *p) { int *q = (int *)p; *q = 9; }
int f(int i) { const int *ip = t[i]; w(ip); return ip[0]; }
