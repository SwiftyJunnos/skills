// expect-reject: union member of type _Bool
int f(int x) {
  union { int a; _Bool b; } u;
  u.a = x;
  return u.a;
}
