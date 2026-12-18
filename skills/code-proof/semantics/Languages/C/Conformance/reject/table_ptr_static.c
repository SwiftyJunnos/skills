// expect-reject: pointer type int *const (static local ip
static const int t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { static const int *const ip = t[1]; return ip[i]; }
