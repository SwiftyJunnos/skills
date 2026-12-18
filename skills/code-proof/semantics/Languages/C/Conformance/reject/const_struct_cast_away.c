// expect-reject: pointer argument other than &x
struct div32 { unsigned magic; unsigned char more; };
void set(struct div32 *d) { d->magic = 0; }
void via(const struct div32 *d) { set((struct div32 *)d); }
unsigned f(unsigned m) {
  struct div32 d = {m, 0};
  via(&d);
  return d.magic;
}
