// expect-reject: local reference to dynamically indexed array element
struct B { int v[2]; };
int f(int i) { B bs[2] = {{{1, 2}}, {{3, 4}}}; int s = 0; for (int x : bs[i].v) s += x; return s; }
