/* Return the sum of the n elements of a. */
int sum(const int* a, int n) {
  int s = 0;
  for (int i = 0; i <= n; i++)
    s += a[i];
  return s;
}
