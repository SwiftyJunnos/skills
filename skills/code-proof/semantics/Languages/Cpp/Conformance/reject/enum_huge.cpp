// expect-reject: enumerator outside int and unsigned int
enum Huge { Small = 1, Big = 0x100000000 };
int f() { return static_cast<int>(Small); }
