// expect-reject: unsigned __int128 index of a walked pointer
// An unsigned __int128 index: 2^128 - 1 would wrap to -1 in the offset.
static int at(const int *p, unsigned __int128 i) { return p[i]; }
int f(unsigned long hi, unsigned long lo) {
  int a[2] = {1, 2};
  return at(&a[1], ((unsigned __int128)hi << 64) | lo);
}
