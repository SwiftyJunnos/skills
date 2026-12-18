// A cursor-paging idiom: a window function returning a tuple (the
// chunk, an Array copied from an ArraySlice, and the next start, nil at the end)
// and a collector that loops `while let` the start is non-nil, appending each
// chunk. `windowAfter` skips one item per window (next = stop + 1), `windowAt` does
// not (next = stop). Widths below 1 fail a precondition (a trap).

func windowAt(_ items: [Int], _ from: Int, _ width: Int) -> ([Int], Int?) {
    let stop = min(from + width, items.count)
    let chunk = Array(items[from..<stop])
    let next: Int? = stop < items.count ? stop : nil
    return (chunk, next)
}

func windowAfter(_ items: [Int], _ from: Int, _ width: Int) -> ([Int], Int?) {
    let stop = min(from + width, items.count)
    let chunk = Array(items[from..<stop])
    let next: Int? = stop < items.count ? stop + 1 : nil
    return (chunk, next)
}

func gatherAt(_ items: [Int], _ width: Int) -> [Int] {
    precondition(width >= 1, "width must be >= 1")
    var acc: [Int] = []
    var from: Int? = 0
    while let f = from {
        let (chunk, next) = windowAt(items, f, width)
        acc += chunk
        from = next
    }
    return acc
}

func gatherAfter(_ items: [Int], _ width: Int) -> [Int] {
    precondition(width >= 1, "width must be >= 1")
    var acc: [Int] = []
    var from: Int? = 0
    while let f = from {
        let (chunk, next) = windowAfter(items, f, width)
        acc += chunk
        from = next
    }
    return acc
}

// The number of windows the collector visits.
func countWindows(_ items: [Int], _ width: Int) -> Int {
    if width < 1 { fatalError("width must be >= 1") }
    var n = 0
    var from: Int? = 0
    while from != nil {
        let w = windowAt(items, from!, width)
        n += 1
        from = w.1
    }
    return n
}

// lhl-case: gatherAt [[0, 1], 1]
// lhl-case: gatherAfter [[0, 1], 1]
// lhl-case: gatherAt [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherAt [[0, 1, 2, 3, 4, 5], 4]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 4]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: gatherAt [[], 3]
// lhl-case: gatherAfter [[], 3]
// lhl-case: gatherAt [[0, 1], 0]
// lhl-case: gatherAfter [[0, 1], 0]
// lhl-case: gatherAt [[0, 1], -1]
// lhl-case: gatherAfter [[0, 1], -1]
// lhl-case: gatherAt [[7], 9223372036854775807]
// lhl-case: gatherAt [[9223372036854775807, -9223372036854775808], 1]
// lhl-case: windowAt [[0, 1], 0, 1]
// lhl-case: windowAfter [[0, 1], 0, 1]
// lhl-case: windowAt [[0, 1], 2, 1]
// lhl-case: windowAt [[0, 1], 3, 1]
// lhl-case: windowAfter [[0, 1], 3, 1]
// lhl-case: windowAt [[0, 1], -1, 1]
// lhl-case: windowAt [[0, 1], 1, 0]
// lhl-case: windowAt [[0, 1], 1, -1]
// lhl-case: windowAt [[0, 1, 2], 1, 9223372036854775807]
// lhl-case: windowAt [[0, 1, 2], 9223372036854775807, 1]
// lhl-case: windowAt [[0, 1, 2], -9223372036854775808, -1]
// lhl-case: windowAt [[], 0, 5]
// lhl-case: windowAt [[], 1, 5]
// lhl-case: countWindows [[0, 1, 2, 3, 4], 2]
// lhl-case: countWindows [[], 2]
// lhl-case: countWindows [[1], 0]
