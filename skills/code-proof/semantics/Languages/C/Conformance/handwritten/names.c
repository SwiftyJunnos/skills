// Names next to the reserved ones: the harness reserves main and lhl_*, the C
// library its file-scope names and macros (C17 7.1.3, 7.31). Block-scope names
// and fields may reuse library function names (they do not reach the harness);
// file-scope names may not. Object-like macros are fine (the harness undefines
// them before its own includes).
#include <stdbool.h>

#define LIMIT 3
#define lhlx 2

struct counter { int total; int next; bool full; };

int count(int printf) {
  int atoi = printf + LIMIT;
  int lhl = atoi * lhlx;
  return lhl;
}

struct counter toggle(struct counter c) {
  struct counter d = c;
  d.full = !c.full;
  d.next = c.total + 1;
  return d;
}

int index_of(int Main) {
  int main_ = Main;
  return main_ + 1;
}

// lhl-case: count [4]
// lhl-case: toggle [[1,2,false]]
// lhl-case: index_of [9]
