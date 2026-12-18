// A cursor-paging idiom: a window function returning [chunk, next]
// (next null at the end) and a collector that loops until the cursor is null,
// appending each chunk with push(...chunk). `windowAfter` skips one item per
// window (next = end + 1), `windowAt` does not (next = end).
type Window = [number[], number | null];

function windowAt(items: number[], from: number, width: number): Window {
  const stop = Math.min(from + width, items.length);
  const chunk = items.slice(from, stop);
  const next = stop < items.length ? stop : null;
  return [chunk, next];
}

function windowAfter(items: number[], from: number, width: number): Window {
  const stop = Math.min(from + width, items.length);
  const chunk = items.slice(from, stop);
  const next = stop < items.length ? stop + 1 : null;
  return [chunk, next];
}

function gatherAt(items: number[], width: number): number[] {
  if (width < 1) {
    throw new RangeError("width must be >= 1");
  }
  const acc: number[] = [];
  let from: number | null = 0;
  while (from !== null) {
    const [chunk, next] = windowAt(items, from, width);
    acc.push(...chunk);
    from = next;
  }
  return acc;
}

function gatherAfter(items: number[], width: number): number[] {
  if (width < 1) {
    throw new RangeError("width must be >= 1");
  }
  const acc: number[] = [];
  let from: number | null = 0;
  while (from !== null) {
    const [chunk, next] = windowAfter(items, from, width);
    acc.push(...chunk);
    from = next;
  }
  return acc;
}

// lhl-case: gatherAt [[], 1]
// lhl-case: gatherAt [[0, 1], 1]
// lhl-case: gatherAfter [[0, 1], 1]
// lhl-case: gatherAt [[1, 2, 3, 4, 5], 2]
// lhl-case: gatherAfter [[1, 2, 3, 4, 5], 2]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherAt [[1, 2, 3, 4, 5], 9]
// lhl-case: gatherAt [[1, 2], 0]
// lhl-case: gatherAfter [[1, 2], 0]
// lhl-case: gatherAt [[1, 2], -1]
// lhl-case: gatherAfter [[1, 2], -1]
// lhl-case: windowAt [[1, 2, 3], 1, 1]
// lhl-case: windowAfter [[1, 2, 3], 1, 1]
// lhl-case: windowAt [[1, 2, 3], 3, 1]
// lhl-case: windowAt [[1, 2, 3], 5, 1]
// lhl-case: windowAfter [[1, 2, 3], 5, 1]
// lhl-case: windowAt [[1, 2, 3], -1, 2]
// lhl-case: windowAt [[1, 2, 3], 0, -2]
// lhl-case: windowAt [[1, 2, 3], 0, 0]
// lhl-case: windowAt [[1, 2, 3], 9007199254740991, 1]
// lhl-case: windowAt [[1, 2, 3], 9007199254740990, 1]
// lhl-case: windowAfter [[1, 2, 3], 2, 9007199254740991]
// lhl-case: windowAfter [[1, 2, 3], -9007199254740991, 9007199254740991]
// lhl-case: gatherAt [[1, 2, 3], 9007199254740991]
// lhl-case: gatherAfter [[1, 2, 3], 9007199254740991]
