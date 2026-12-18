// expect-reject: integer literal of type unsigned int converted to int
static int id(int x) { return x; }
int f(void) {
  return id(0x80000000);
}
