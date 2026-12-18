// expect-reject: enum without enumerators
enum class E : int;
enum class E : int { A, B };
int f() { return static_cast<int>(E::B); }
