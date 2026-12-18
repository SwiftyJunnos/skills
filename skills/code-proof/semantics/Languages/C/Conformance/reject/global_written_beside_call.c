// expect-reject: named elsewhere in the statement
int flags;
static int raise_flag(int v) { flags |= v; return v; }
int f(int v) { flags += raise_flag(v); return flags; }
