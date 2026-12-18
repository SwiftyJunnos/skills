// A cursor-paging idiom: a window over a bounded list,
// with an exclusive stop cursor (`next = stop`) and the off-by-one variant
// (`next = stop + 1`), a collector that aborts on a width below 1, and the
// integer limits (INT_MAX widths overflow the cursor arithmetic: undefined).
#include <stdbool.h>
#include <stdlib.h>
#include <limits.h>

#define SLOTS 6

struct row { int v[SLOTS]; int n; };
struct window { struct row got; int resume; bool more; };

static int lesser(int a, int b) {
  return a < b ? a : b;
}

struct window take_exact(struct row r, int from, int width) {
  int stop = lesser(from + width, r.n);
  struct window w = {{{0}, 0}, 0, false};
  for (int k = from; k < stop; k++) {
    w.got.v[w.got.n] = r.v[k];
    w.got.n += 1;
  }
  if (stop < r.n) {
    w.resume = stop;
    w.more = true;
  }
  return w;
}

struct window take_skip(struct row r, int from, int width) {
  int stop = lesser(from + width, r.n);
  struct window w = {{{0}, 0}, 0, false};
  for (int k = from; k < stop; k++) {
    w.got.v[w.got.n] = r.v[k];
    w.got.n += 1;
  }
  if (stop < r.n) {
    w.resume = stop + 1;
    w.more = true;
  }
  return w;
}

struct row gather(struct row r, int width, bool skip) {
  if (width < 1) abort();
  struct row acc = {{0}, 0};
  int at = 0;
  bool go = true;
  while (go) {
    struct window w = skip ? take_skip(r, at, width) : take_exact(r, at, width);
    for (int k = 0; k < w.got.n; k++) {
      acc.v[acc.n] = w.got.v[k];
      acc.n++;
    }
    at = w.resume;
    go = w.more;
  }
  return acc;
}

int count_pages(struct row r, int width) {
  if (width < 1) abort();
  int pages = 0;
  int at = 0;
  do {
    struct window w = take_exact(r, at, width);
    pages++;
    if (!w.more) break;
    at = w.resume;
  } while (1);
  return pages;
}

int edge(int width) {
  return lesser(INT_MAX - width, INT_MIN + width);
}

// lhl-case: gather [[[0,1],2],1,false]
// lhl-case: gather [[[0,1],2],1,true]
// lhl-case: gather [[[0,1,2,3,4,5],6],1,true]
// lhl-case: gather [[[0,1,2,3,4,5],6],2,true]
// lhl-case: gather [[[0,1,2,3,4,5],6],2,false]
// lhl-case: gather [[[7,8,9],3],100,false]
// lhl-case: gather [[[],0],1,false]
// lhl-case: gather [[[0,1],2],0,false]
// lhl-case: gather [[[0,1],2],-1,true]
// lhl-case: gather [[[0,1],2],-2147483648,false]
// lhl-case: gather [[[0,1],2],2147483647,false]
// lhl-case: take_exact [[[1,2,3],3],5,2]
// lhl-case: take_exact [[[1,2,3],3],3,1]
// lhl-case: take_exact [[[1,2,3],3],1,2147483647]
// lhl-case: take_skip [[[1,2,3],3],0,2]
// lhl-case: take_skip [[[1,2,3],3],-1,1]
// lhl-case: take_exact [[[2147483647,-2147483648],2],0,1]
// lhl-case: count_pages [[[1,2,3,4,5],5],2]
// lhl-case: count_pages [[[1,2,3,4,5,6],6],3]
// lhl-case: count_pages [[[1],1],0]
// lhl-case: edge [0]
// lhl-case: edge [2147483647]
// lhl-case: edge [-1]
// lhl-case: gather [[[0,1,2],7],1,false]
