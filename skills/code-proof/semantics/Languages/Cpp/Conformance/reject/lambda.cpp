// expect-reject: lambda
int f() { []() { return 1; }; return 0; }
