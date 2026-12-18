// expect-reject: switch
func f(_ a: Int) -> Int {
    switch a {
    case 0: return 1
    default: return 2
    }
}
