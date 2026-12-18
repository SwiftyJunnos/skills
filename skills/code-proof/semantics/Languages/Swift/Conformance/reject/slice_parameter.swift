// expect-reject: ArraySlice<Int> parameters
// No case argument converts to an ArraySlice (Ty has no slice); accepted, the
// entry function would be STUCK where Swift runs.
func f(_ xs: ArraySlice<Int>) -> Int { return xs.startIndex + xs.count + xs[1] }
