// expect-reject: pointer argument other than &x
static const int t[2][2] = {{1, 2}, {3, 4}};
int get(const int *p) { return *p; }
int f(int i) { return get(t[i]); }
