// Brackets inside comments and strings are not code: the frontend's raw
// bracket guard skips // and /* */ comments and single-quoted strings, so
// these unbalanced brackets ((( ]]] }}} are accepted where the parser accepts them.
/* a block comment: ) ] } ( [ {
   over lines, with a lone * and / inside: * / */

function check(int $x): int {
  if ($x < 0) { // )))
    throw new InvalidArgumentException('negative ))) ]]] }}}');
  }
  /* (( */ return $x + 1; // {{{
}

function pick(int $x): int {
  if ($x === 0) {
    throw new RuntimeException('(((((');
  }
  return check($x) /* ] */ - 1;
}

// lhl-case: check [1]
// lhl-case: check [-1]
// lhl-case: pick [0]
// lhl-case: pick [5]
// lhl-case: pick [-3]

// `<?` where the lexer skips it: a // comment and a single-quoted string are
// not an opening tag (DIVERGENCES.md: the raw `if "<?" in text` check rejected these;
// HHVM lints them clean), while a real header still rejects
// (`reject/hh_header.hack`).
function open_tag_ok(int $x): int {
  // a <? comment, and <?hh here too
  if ($x < 0) {
    throw new InvalidArgumentException('a <? b and <?hh in a string');
  }
  /* a block <? comment */
  return $x + 1;
}

// lhl-case: open_tag_ok [2]
// lhl-case: open_tag_ok [-1]
