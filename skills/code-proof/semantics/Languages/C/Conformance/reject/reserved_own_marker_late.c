// expect-reject: reserved name _Span (C library)
struct _Span { int lo; int hi; };
int f(struct _Span s) { return s.hi; }
//  lhl-implementation
