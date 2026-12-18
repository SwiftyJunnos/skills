// expect-reject: C++ exceptions
int f(int x) { try { return x; } catch (...) { return 0; } }
