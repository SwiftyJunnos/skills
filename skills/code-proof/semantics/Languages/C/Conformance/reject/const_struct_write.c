// expect-reject: with const-qualified type
struct div32 { unsigned magic; unsigned char more; };
unsigned bump(const struct div32 *d) {
  d->magic += 1;
  return d->magic;
}
unsigned f(unsigned m) {
  struct div32 d = {m, 0};
  return bump(&d);
}
