// expect-reject: pointer type
constexpr const int* kNull = nullptr;
int f() { return kNull == nullptr; }
