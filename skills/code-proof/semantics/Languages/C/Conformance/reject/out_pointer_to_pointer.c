// expect-reject: a pointer to a pointer
void set(int **pp) { **pp = 1; }
int f(int a) { return a; }
