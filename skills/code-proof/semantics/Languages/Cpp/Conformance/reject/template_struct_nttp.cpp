// expect-reject: non-type template parameter of type
struct P { int x; };
template <P p> int getx() { return p.x; }
int f() { return getx<P{3}>(); }
