// expect-reject: pointer type
template <typename T> T first(const T* p) { return p[0]; }
int f() { int a[2] = {4, 5}; return first(a); }
