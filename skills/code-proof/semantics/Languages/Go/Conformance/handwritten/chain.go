// An acyclic call chain at the static bound (64 functions, Frontend
// gotolhl/trans.go maxCallDepth): accepted, and both sides agree.
package main

func c1(x int) int  { return c2(x + 1) }
func c2(x int) int  { return c3(x + 2) }
func c3(x int) int  { return c4(x + 3) }
func c4(x int) int  { return c5(x + 4) }
func c5(x int) int  { return c6(x + 5) }
func c6(x int) int  { return c7(x + 6) }
func c7(x int) int  { return c8(x + 7) }
func c8(x int) int  { return c9(x + 8) }
func c9(x int) int  { return c10(x + 9) }
func c10(x int) int { return c11(x + 10) }
func c11(x int) int { return c12(x + 11) }
func c12(x int) int { return c13(x + 12) }
func c13(x int) int { return c14(x + 13) }
func c14(x int) int { return c15(x + 14) }
func c15(x int) int { return c16(x + 15) }
func c16(x int) int { return c17(x + 16) }
func c17(x int) int { return c18(x + 17) }
func c18(x int) int { return c19(x + 18) }
func c19(x int) int { return c20(x + 19) }
func c20(x int) int { return c21(x + 20) }
func c21(x int) int { return c22(x + 21) }
func c22(x int) int { return c23(x + 22) }
func c23(x int) int { return c24(x + 23) }
func c24(x int) int { return c25(x + 24) }
func c25(x int) int { return c26(x + 25) }
func c26(x int) int { return c27(x + 26) }
func c27(x int) int { return c28(x + 27) }
func c28(x int) int { return c29(x + 28) }
func c29(x int) int { return c30(x + 29) }
func c30(x int) int { return c31(x + 30) }
func c31(x int) int { return c32(x + 31) }
func c32(x int) int { return c33(x + 32) }
func c33(x int) int { return c34(x + 33) }
func c34(x int) int { return c35(x + 34) }
func c35(x int) int { return c36(x + 35) }
func c36(x int) int { return c37(x + 36) }
func c37(x int) int { return c38(x + 37) }
func c38(x int) int { return c39(x + 38) }
func c39(x int) int { return c40(x + 39) }
func c40(x int) int { return c41(x + 40) }
func c41(x int) int { return c42(x + 41) }
func c42(x int) int { return c43(x + 42) }
func c43(x int) int { return c44(x + 43) }
func c44(x int) int { return c45(x + 44) }
func c45(x int) int { return c46(x + 45) }
func c46(x int) int { return c47(x + 46) }
func c47(x int) int { return c48(x + 47) }
func c48(x int) int { return c49(x + 48) }
func c49(x int) int { return c50(x + 49) }
func c50(x int) int { return c51(x + 50) }
func c51(x int) int { return c52(x + 51) }
func c52(x int) int { return c53(x + 52) }
func c53(x int) int { return c54(x + 53) }
func c54(x int) int { return c55(x + 54) }
func c55(x int) int { return c56(x + 55) }
func c56(x int) int { return c57(x + 56) }
func c57(x int) int { return c58(x + 57) }
func c58(x int) int { return c59(x + 58) }
func c59(x int) int { return c60(x + 59) }
func c60(x int) int { return c61(x + 60) }
func c61(x int) int { return c62(x + 61) }
func c62(x int) int { return c63(x + 62) }
func c63(x int) int { return c64(x + 63) }
func c64(x int) int { return x }

// lhl-case: c1 [0]
// lhl-case: c1 [9223372036854775807]
// lhl-case: c64 [-5]
