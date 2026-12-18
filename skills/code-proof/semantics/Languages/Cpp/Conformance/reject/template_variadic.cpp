// expect-reject: variadic template
template <typename... T> int count(T... xs) { return sizeof...(xs); }
int f() { return count(1, 2, 3); }
