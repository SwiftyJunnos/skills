// expect-reject: aliased reference argument and index
void bump(int& a, int& b) { a += 1; b += 1; }
int f(int i) { int arr[3] = {1, 2, 3}; bump(arr[i], i); return arr[0] + i; }
