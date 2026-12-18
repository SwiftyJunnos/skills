// expect-reject: thread-local global variable
_Thread_local int flags;
int f(void) { flags++; return flags; }
