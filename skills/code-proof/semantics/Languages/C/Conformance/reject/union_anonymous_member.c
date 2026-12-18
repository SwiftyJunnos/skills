// expect-reject: unnamed field
union u { unsigned w; struct { unsigned short lo, hi; }; };
unsigned f(unsigned a) { union u x; x.w = a; return x.lo; }
