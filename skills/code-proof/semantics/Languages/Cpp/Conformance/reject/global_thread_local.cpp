// expect-reject: thread-local variable
thread_local const int kLimit = 5;
int f() { return kLimit; }
