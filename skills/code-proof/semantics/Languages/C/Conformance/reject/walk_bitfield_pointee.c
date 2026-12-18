// expect-reject: to a type holding a union or a bit-field
// A walked pointer to a struct with a bit-field.
struct f { unsigned lo : 4; unsigned hi : 4; };
static unsigned top(const struct f *p, int i) { return p[i].hi; }
unsigned g(unsigned x) { struct f a[2] = {{1, 2}, {3, x & 15u}}; return top(a, 1); }
