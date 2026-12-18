/* factorial.c */

/* Return n! = 1 * 2 * ... * n, with 0! = 1. Requires 0 <= n <= 12, so that
   the result fits in an int. */
int factorial(int n) {
  if (n == 0)
    return 1;
  return n * factorial(n - 1);
}
