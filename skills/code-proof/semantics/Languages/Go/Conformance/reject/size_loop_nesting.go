// expect-reject: for loops nested deeper than 8
// Nine nested for loops: beyond maxLoopNesting (the iterations multiply; 30
// nested two-iteration loops run 2^30 times).
package main

func f(n int) int {
	for i0 := 0; i0 < 2; i0++ { for i1 := 0; i1 < 2; i1++ { for i2 := 0; i2 < 2; i2++ { for i3 := 0; i3 < 2; i3++ { for i4 := 0; i4 < 2; i4++ { for i5 := 0; i5 < 2; i5++ { for i6 := 0; i6 < 2; i6++ { for i7 := 0; i7 < 2; i7++ { for i8 := 0; i8 < 2; i8++ { n++ } } } } } } } } }
	return n
}
