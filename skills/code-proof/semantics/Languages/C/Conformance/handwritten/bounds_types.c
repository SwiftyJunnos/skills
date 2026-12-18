// The frontend's type-nesting bound, at the bound: struct s31 is nested 64 deep
// (c2lhl.py type_depth: int 1, an array or struct one more than its element or
// deepest field; b0 is 2, each s<k> = struct of an array adds 2). The case runner's
// argument conversion has fuel C.typeFuel >= MAX_TYPE_DEPTH (Semantics/Run.lean);
// a zero-padded argument (`[[]]`) needs the zero value at every depth. Generated
// by a loop; one past the bound is reject/type_depth.c.

struct b0 { int x; };
struct s1 { struct b0 a[1]; };
struct s2 { struct s1 a[1]; };
struct s3 { struct s2 a[1]; };
struct s4 { struct s3 a[1]; };
struct s5 { struct s4 a[1]; };
struct s6 { struct s5 a[1]; };
struct s7 { struct s6 a[1]; };
struct s8 { struct s7 a[1]; };
struct s9 { struct s8 a[1]; };
struct s10 { struct s9 a[1]; };
struct s11 { struct s10 a[1]; };
struct s12 { struct s11 a[1]; };
struct s13 { struct s12 a[1]; };
struct s14 { struct s13 a[1]; };
struct s15 { struct s14 a[1]; };
struct s16 { struct s15 a[1]; };
struct s17 { struct s16 a[1]; };
struct s18 { struct s17 a[1]; };
struct s19 { struct s18 a[1]; };
struct s20 { struct s19 a[1]; };
struct s21 { struct s20 a[1]; };
struct s22 { struct s21 a[1]; };
struct s23 { struct s22 a[1]; };
struct s24 { struct s23 a[1]; };
struct s25 { struct s24 a[1]; };
struct s26 { struct s25 a[1]; };
struct s27 { struct s26 a[1]; };
struct s28 { struct s27 a[1]; };
struct s29 { struct s28 a[1]; };
struct s30 { struct s29 a[1]; };
struct s31 { struct s30 a[1]; };

int deepest(struct s31 v) {
  return v.a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].x;
}

struct s31 bump(struct s31 v) {
  struct s31 w = v;
  w.a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].x = v.a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].x + 1;
  return w;
}

// lhl-case: deepest [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[5]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
// lhl-case: deepest [[[]]]
// lhl-case: bump [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[-3]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
// lhl-case: bump [[[]]]
