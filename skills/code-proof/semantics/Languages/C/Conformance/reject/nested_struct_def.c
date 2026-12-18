// expect-reject: nested struct definition
struct o { struct i { int x; } in; int y; };
int f(int a) {
  return a;
}
