// expect-reject: reserved name __builtin_popcount (a keyword or builtin of the compiler)
// lhl-implementation
typedef int __builtin_popcount;
__builtin_popcount f(__builtin_popcount a) { return a; }
