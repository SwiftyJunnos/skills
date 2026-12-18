// expect-reject: read of p, which may be uninitialised
struct pt { int x; int y; };
void set(struct pt *q) { q->x = 1; q->y = 2; }
int f(void) {
  struct pt p;
  set(&p);
  return p.x;
}
