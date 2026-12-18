// expect-reject: range-based for loop with an init statement
int f() { int a[3] = {1, 2, 3}; int s = 0; for (int k = 2; int x : a) s += x * k; return s; }
