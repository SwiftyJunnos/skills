// expect-reject: type nesting deeper than 64
// One past the bound of handwritten/bounds_types.c: struct s32 is nested 65 deep.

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
struct s32 { struct s31 x; };

int deepest(struct s31 v) {
  return v.a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].a[0].x;
}
