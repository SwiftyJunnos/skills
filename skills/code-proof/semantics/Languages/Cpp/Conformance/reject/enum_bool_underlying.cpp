// expect-reject: enum with underlying type bool
enum class B : bool { No, Yes };
int f() { return static_cast<int>(B::Yes); }
