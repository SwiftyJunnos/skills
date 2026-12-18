// expect-reject: enum spelling enum a for two enum types
typedef enum { X } a;
enum a { Y = -1 };
int f(a v) {
  return v;
}
