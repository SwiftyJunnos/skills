// expect-reject: ++ or -- inside an expression in a loop condition, a conditional operand or a comma operand
int f(int a) { int x = a; return a > 0 ? x++ : x; }
