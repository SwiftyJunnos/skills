// expect-reject: macro redefining errno
// The program's own object named errno (a reserved macro name).
static int errno_like = 0;
#define errno errno_like
int f(void) { errno = 3; return errno; }
