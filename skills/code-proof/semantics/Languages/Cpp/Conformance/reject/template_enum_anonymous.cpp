// expect-reject: non-type template parameter of an anonymous enum type
enum { One = 1, Two = 2 };
template <decltype(One) V> int get() { return V; }
int f() { return get<Two>(); }
