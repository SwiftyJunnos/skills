// expect-reject: address of a static const object
static const int k = 3;
int get(const int *p) { return *p; }
int f(int a) { return a + get(&k); }
