// expect-reject: type named like a standard integer type
namespace ns {
using size_t = int;
size_t half(size_t x) { return x / 2; }
}
int f(int x) { return ns::half(x); }
