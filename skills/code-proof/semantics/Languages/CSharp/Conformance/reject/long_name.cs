// expect-reject: method name: longer than 32 characters
static class P {
    static long mmmmmmmmmmmmmmmmmmmmmmmmmmmmmmmmm(long a) => a;
}
