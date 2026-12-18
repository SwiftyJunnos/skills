// expect-reject: ++ or -- inside an expression in a loop condition, a conditional operand or a comma operand
int f(int n) { int i = 0; int s = 0; while (i++ < n) { s += i; } return s; }
