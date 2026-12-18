// A cursor-paging idiom: a window of a vec from a position,
// the next position or null at the end, and a loop collecting every window.
// `window_after` advances to stop + 1 (skips an element), `window_at` to stop.
use namespace HH\Lib\{C, Vec};

function window_after(vec<int> $src, int $pos, int $width): (vec<int>, ?int) {
  $stop = (int)min($pos + $width, C\count($src));
  $chunk = Vec\slice($src, $pos, $stop - $pos);
  $after = null;
  if ($stop < C\count($src)) {
    $after = $stop + 1;
  }
  return tuple($chunk, $after);
}

function window_at(vec<int> $src, int $pos, int $width): (vec<int>, ?int) {
  $stop = (int)min($pos + $width, C\count($src));
  $chunk = Vec\slice($src, $pos, $stop - $pos);
  $after = $stop < C\count($src) ? $stop : null;
  return tuple($chunk, $after);
}

function collect_after(vec<int> $src, int $width): vec<int> {
  if ($width < 1) {
    throw new InvalidArgumentException('width must be >= 1');
  }
  $acc = vec[];
  $pos = 0;
  while ($pos !== null) {
    list($chunk, $pos) = window_after($src, $pos, $width);
    $acc = Vec\concat($acc, $chunk);
  }
  return $acc;
}

function collect_at(vec<int> $src, int $width): vec<int> {
  if ($width < 1) {
    throw new InvalidArgumentException('width must be >= 1');
  }
  $acc = vec[];
  $pos = 0;
  while ($pos !== null) {
    list($chunk, $next) = window_at($src, $pos, $width);
    for ($k = 0; $k < C\count($chunk); $k++) {
      $acc[] = $chunk[$k];
    }
    $pos = $next;
  }
  return $acc;
}

// lhl-case: collect_after [[0, 1], 1]
// lhl-case: collect_at [[0, 1], 1]
// lhl-case: collect_after [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: collect_after [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: collect_at [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: collect_at [[0, 1, 2, 3, 4], 3]
// lhl-case: collect_after [[], 1]
// lhl-case: collect_at [[], 1]
// lhl-case: collect_after [[7], 0]
// lhl-case: collect_at [[7], -1]
// lhl-case: collect_at [[7], -9223372036854775808]
// lhl-case: collect_at [[1, 2, 3], 9223372036854775807]
// lhl-case: collect_after [[1, 2, 3], 9223372036854775807]
// lhl-case: window_after [[0, 1], 0, 1]
// lhl-case: window_at [[0, 1], 0, 1]
// lhl-case: window_after [[0, 1], 2, 1]
// lhl-case: window_after [[0, 1], 3, 1]
// lhl-case: window_at [[0, 1], 3, 1]
// lhl-case: window_after [[0, 1], -1, 1]
// lhl-case: window_at [[0, 1, 2], -3, 2]
// lhl-case: window_at [[0, 1, 2], -4, 2]
// lhl-case: window_after [[0, 1], 9223372036854775807, 1]
// lhl-case: window_at [[0, 1], 9223372036854775807, 1]
// lhl-case: window_at [[0, 1], 0, -1]
// lhl-case: window_at [[0, 1], 0, 0]
// lhl-case: window_at [[0, 1], 1, -9223372036854775808]
// lhl-case: window_after [[9223372036854775807, -9223372036854775808], 0, 5]
