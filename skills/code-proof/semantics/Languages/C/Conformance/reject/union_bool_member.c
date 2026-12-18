// expect-reject: union member of type _Bool
union u { int a; _Bool b; };
int f(int a) { union u x; x.a = a; return x.a; }
