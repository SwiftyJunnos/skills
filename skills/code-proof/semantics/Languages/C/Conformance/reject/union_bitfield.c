// expect-reject: bit-field in a union
union u { unsigned w; unsigned lo : 16; };
unsigned f(unsigned a) { union u x; x.w = a; return x.lo; }
