// expect-reject: reserved name _IO_EOF_SEEN (a macro of the C library or the compiler)
// lhl-implementation
struct s { int _IO_EOF_SEEN; };
int f(struct s x) { return x._IO_EOF_SEEN; }
