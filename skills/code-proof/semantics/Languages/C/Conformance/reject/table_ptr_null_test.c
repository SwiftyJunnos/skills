// expect-reject: null test of a pointer
static const int t[2][3] = {{1,2,3},{4,5,6}};
int f(int i) { const int *ip = t[i]; int k = ip[0] + (ip == 0); return k; }
