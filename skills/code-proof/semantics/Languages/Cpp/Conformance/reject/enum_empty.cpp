// expect-reject: enum without enumerators
enum class E {};
int f(int x) { return static_cast<int>(static_cast<E>(x)); }
