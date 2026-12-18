// expect-reject: integer literal of type unsigned long converted to int
// An unsigned literal wider than the target is not the wrap of one Q-format
// constant: rejected (clang warns the value changes).
int f(void) {
  int x = 0;
  x = 0x100000000u;
  return x;
}
