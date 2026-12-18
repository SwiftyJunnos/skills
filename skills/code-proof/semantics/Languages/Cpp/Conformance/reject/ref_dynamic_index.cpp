// expect-reject: dynamically indexed
int f(int i) { int a[3] = {1, 2, 3}; int& r = a[i]; return r; }
