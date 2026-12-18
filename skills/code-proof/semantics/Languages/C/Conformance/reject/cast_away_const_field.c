// expect-reject: const object d passed to bump
struct c { int v; int cache; };
void bump(const int *p) { *(int *)p += 1; }
int f(int v) {
  const struct c d = {v, 0};
  bump(&d.cache);
  return d.v;
}
