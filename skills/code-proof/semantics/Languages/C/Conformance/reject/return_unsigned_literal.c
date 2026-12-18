// expect-reject: integer literal of type unsigned int converted to int
// Only an initializer or assigned value admits an unsigned literal
// converted to a signed type, not a returned one.
int f(void) {
  return 0x80000000;
}
