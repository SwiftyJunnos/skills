// Loops and calls that take real work, well inside the interpreter's step
// budget (STEPS in oracle/hooks.py; README, Limits): nested loops, a tree of
// calls (each level calls the next twice), and a vec walked many times.
use namespace HH\Lib\{C, Vec};

function cube(int $n): int {
  $s = 0;
  for ($i = 0; $i < $n; $i++) {
    for ($j = 0; $j < $n; $j++) {
      for ($k = 0; $k < $n; $k++) {
        $s++;
      }
    }
  }
  return $s;
}

function t0(int $x): int { return t1($x) + t1($x + 1); }
function t1(int $x): int { return t2($x) + t2($x + 1); }
function t2(int $x): int { return t3($x) + t3($x + 1); }
function t3(int $x): int { return t4($x) + t4($x + 1); }
function t4(int $x): int { return t5($x) + t5($x + 1); }
function t5(int $x): int { return t6($x) + t6($x + 1); }
function t6(int $x): int { return t7($x) + t7($x + 1); }
function t7(int $x): int { return t8($x) + t8($x + 1); }
function t8(int $x): int { return t9($x) + t9($x + 1); }
function t9(int $x): int { return $x; }

function walks(int $n): int {
  $v = vec[];
  for ($i = 0; $i < 100; $i++) {
    $v[] = $i;
  }
  $s = 0;
  $k = 0;
  for ($r = 0; $r < $n; $r++) {
    $s += C\count(Vec\slice($v, $k)) + $v[$k];
    $k++;
    if ($k === 100) {
      $k = 0;
    }
  }
  return $s;
}

// lhl-case: cube [20]
// lhl-case: t0 [0]
// lhl-case: t0 [9223372036854775807]
// lhl-case: walks [1000]
