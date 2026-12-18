"""Strings with line breaks, other control characters and backslashes: each
outcome stays one line (`s<n>:<text>` escapes them; tools/README.md, outcome
format), so a returned newline cannot shift the outcomes of the cases after it."""


def nl(s):
    return s + "\n" + s


# lhl-case: nl ["a"]
# lhl-case: nl [""]


def ctl(s):
    return ("\r\t\x00\x1f\x7f", s, len("\r\n"), "\\n", "\u2028\x85")


# lhl-case: ctl ["b"]
# lhl-case: ctl ["\n"]


def after(s, xs):
    # The case after a multi-line result must be compared with its own outcome.
    return (s + "\n", xs[0])


# lhl-case: after ["x", [1]]
# lhl-case: after ["y", []]
# lhl-case: nl ["z"]


def lean_escapes(s):
    # Constants Lean writes as escapes: \b \f \v NUL DEL U+2028, backslash, quote.
    return ("\b\f\v\x00\x7f\u2028\\\"'", s, len(s))


# lhl-case: lean_escapes ["\b\f\u000b\u0000\u007f\u2028\\\""]
# lhl-case: lean_escapes ["\u0085\u001b\u00e9\ud83d\ude00"]
