// Control flow: if/else chains, while, do-while, for with every clause
// optional, break and continue in nested loops (continue in a for runs the
// step), early return, and functions calling functions.

int classify(int x) {
  if (x < 0) return -1;
  else if (x == 0) return 0;
  else if (x < 10) return 1;
  return 2;
}

int sum_to(int n) {
  int s = 0;
  for (int i = 1; i <= n; i++) s += i;
  return s;
}

int skip_odd(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    if (i % 2) continue;
    if (i > 20) break;
    s += i;
  }
  return s;
}

int nested(int n) {
  int c = 0;
  for (int i = 0; i < n; i++) {
    int j = 0;
    while (1) {
      if (j >= i) break;
      j++;
      if (j == 3) continue;
      c++;
    }
  }
  return c;
}

int dowhile(int n) {
  int k = 0;
  do {
    k++;
    n /= 2;
  } while (n);
  return k;
}

int bare_for(int n) {
  int i = 0;
  for (;;) {
    if (i * i >= n) break;
    i++;
  }
  for (; i < n; ) {
    i += 100;
  }
  return i;
}

int empty_body(int n) {
  int i = 0;
  while (i < n) i++;
  for (int j = 0; j < 3; j++) ;
  { ; }
  return i;
}

int collatz(int n) {
  int steps = 0;
  while (n != 1) {
    if (n % 2 == 0) n = n / 2;
    else n = 3 * n + 1;
    steps++;
  }
  return steps;
}

void nothing(int x) {
  if (x) return;
  x = 2;
}

int calls(int n) {
  nothing(n);
  int c = classify(n);
  int s = sum_to(c + 3);
  int d = dowhile(n);
  return c + s + d;
}

// lhl-case: classify [-5]
// lhl-case: classify [0]
// lhl-case: classify [7]
// lhl-case: classify [2147483647]
// lhl-case: sum_to [100]
// lhl-case: sum_to [65535]
// lhl-case: sum_to [65536]
// lhl-case: sum_to [-3]
// lhl-case: skip_odd [10]
// lhl-case: skip_odd [100]
// lhl-case: nested [6]
// lhl-case: dowhile [0]
// lhl-case: dowhile [1000]
// lhl-case: dowhile [-2147483648]
// lhl-case: bare_for [50]
// lhl-case: bare_for [0]
// lhl-case: bare_for [2147483647]
// lhl-case: empty_body [5]
// lhl-case: collatz [27]
// lhl-case: collatz [1]
// lhl-case: collatz [113383]
// lhl-case: nothing [0]
// lhl-case: calls [5]
// lhl-case: calls [-1]
