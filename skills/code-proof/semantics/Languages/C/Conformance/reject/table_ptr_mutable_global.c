// expect-reject: pointer type int * (variable ip)
// A pointer into a mutable global array (it could be reached by name).
static int g[3] = {1,2,3};
int f(int i) { const int *ip = g; return ip[i]; }
