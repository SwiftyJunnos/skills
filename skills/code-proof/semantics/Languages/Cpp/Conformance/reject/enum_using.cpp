// expect-reject: using declaration or directive
enum class Color { Red, Green };
int f() { using enum Color; return static_cast<int>(Green); }
