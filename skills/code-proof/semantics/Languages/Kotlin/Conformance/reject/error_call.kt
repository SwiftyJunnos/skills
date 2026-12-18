// expect-reject: function kotlin/error
fun f(a: Long): Long {
    if (a < 0L) error("neg")
    return a
}
