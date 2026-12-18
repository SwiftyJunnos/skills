// expect-reject: temporary object with cleanups
int f() { const int& r = 5; return r; }
