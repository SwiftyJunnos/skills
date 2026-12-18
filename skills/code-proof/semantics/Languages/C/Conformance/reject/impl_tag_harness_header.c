// expect-reject: reserved name div (a tag named by a header the oracle's translation unit includes)
// lhl-implementation
struct div { int quot; int rem; };
int f(struct div d) { return d.quot; }
