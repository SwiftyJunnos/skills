# PTX frontend: the classification of the accepted slice

The pin is PTX ISA 8.8 for `sm_103a` (`Languages/Ptx/oracle.toml`). PTX has no AST
that a compiler exports, so the units classified here are the module directives, the
declarations, and the instructions with their exact type and modifier suffixes, as
`ptx2lhl.py` tokenizes them. Everything not listed as **accepted** is **rejected**:
the frontend exits 3 with `REJECT <reason> (<construct>, line N)`. There is no
ignored instruction; comments (`//`, `/* */`) are the only text without meaning.

The slice is what a data-parallel elementwise kernel needs: each thread reads a few
16-byte vectors of bf16 from global memory, computes in `f32`, and writes 16-byte
vectors back, in a grid-stride loop over blocks, with no shared memory, no barrier
and no atomic. Buffers may be read at computed offsets, a row count may come from
device memory, and bf16 stores may use stochastic rounding (random bits from a
counter-based generator: 32-bit integer arithmetic and `xor`); nothing outside the
forms listed below is accepted.

Status of each accepted construct: **interp** (an instruction or declaration the
interpreter runs, with unit tests in `Tests/`) or **frontend** (a module-level
form `ptx2lhl.py` checks and drops). `ptx2lhl.py` implements exactly this table;
`Conformance/features_test.py` checks that every program in `Conformance/reject/` is
rejected for its reason. The conformance programs (`Conformance/handwritten/`) run on a
GPU through `Conformance/oracle/oracle.py` and are compared with the interpreter by
`Conformance/difftest.py`; all evidence is **pending the oracle**: no run on the pinned
GPU yet. A pre-check on an A100 (`Conformance/results/sm_80-a100.*`) agrees on every
program that GPU can load, which is all but `setp.gt.bf16` and `cvt.rs`. `Conformance/mutate.py` checks that the unit tests kill every mutant of the
interpreter in `Conformance/mutants.py`.

## Module and kernel declarations

| Construct | Verdict | Meaning, notes |
|---|---|---|
| `.version 8.8` | accepted (frontend) | any other version: rejected |
| `.target sm_103a` | accepted (frontend) | any other target or target modifier: rejected |
| `.address_size 64` | accepted (frontend) | 32: rejected |
| `.visible .entry NAME( params ) [.reqntid X, Y, Z] { body }` | accepted (frontend) | one kernel per module; `.func`, `.extern`, `.weak`, `.maxntid`, `.minnctapersm`, `.maxnreg`, `.pragma`: rejected |
| `.reqntid X, Y, Z` | accepted (interp) | the launch's block shape must equal it, else the launch fails (an outcome, not `ub`) |
| `.param .u64 NAME` | accepted (interp) | a 64-bit scalar |
| `.param .b32 NAME` | accepted (interp) | a 32-bit scalar |
| `.param .align A .b8 NAME[N]` | accepted (interp) | a by-value byte array; read only by `ld.param` at an offset inside it, of a width dividing the alignment |
| `.reg .pred / .b16 / .b32 / .b64 %NAME<N>;` | accepted (frontend) | parameterized register families `%NAME0 .. %NAME(N-1)`; `.f32`, `.u32`, ... register types: rejected (the slice declares only bit types) |
| `$LABEL:` | accepted (frontend) | branch targets inside the body |
| `.global`, `.shared`, `.local`, `.const` variables, `.file`, `.loc`, `.section`, `.alias`, `.callprototype` | rejected | outside the slice |

## Instructions

Operands are registers of the declared family, immediates (decimal or hex integers,
`0fXXXXXXXX` for `f32`), vector braces `{a, b, c, d}` where listed, and address
operands `[reg]`, `[reg+imm]`, `[param+imm]` where listed. The `f32` rules decode the
32-bit register as binary32 and use FloatLib's IEEE 754 operations. A NaN result is
unspecified ("Single-precision instructions return an unspecified NaN", the PTX ISA,
"Floating Point Instructions"): the semantics takes it as a parameter, `Env.nan op args`
(any NaN, chosen per instruction and operand bits), and the oracle comparison treats the
words a conformance program declares floating-point (`fmt=` in `lhl-buf`) up to NaN-ness.

### Control flow and special registers

| Instruction | Verdict | Meaning, notes |
|---|---|---|
| `@%p bra L;`, `@!%p bra L;`, `bra L;` | accepted (interp) | a branch outside the body: rejected |
| `bra.uni L;` | accepted (interp) | as `bra L;`; a guarded `bra.uni` is rejected (`.uni` asserts that the guard is the same in every thread of a warp, which the semantics does not check) |
| `ret;` | accepted (interp) | ends the thread |
| `mov.u32 d, %tid.x / %ntid.x / %ctaid.x / %nctaid.x;` | accepted (interp) | the thread's coordinates in the launch; `.y`, `.z`, `%laneid`, `%warpid`, `%clock*`, `%smid`, ...: rejected |
| predication `@%p` on anything but `bra` | rejected | outside the slice |

### Integer

| Instruction | Verdict | Meaning, notes |
|---|---|---|
| `add.s64`, `sub.s64` | accepted (interp) | wrapping, 64 bits |
| `mul.lo.s64` | accepted (interp) | low 64 bits of the product |
| `mul.hi.u64` | accepted (interp) | high 64 bits of the unsigned 128-bit product |
| `mul.wide.u32` | accepted (interp) | 32 × 32 → 64, unsigned |
| `max.s64` | accepted (interp) | signed maximum |
| `shl.b64`, `shr.u64`, `shl.b32`, `shr.u32` | accepted (interp) | shift amounts ≥ the width give 0 (the PTX ISA, "shl", "shr": clamped) |
| `and.b32`, `or.b32`, `xor.b32`, `and.b64`, `or.b64`, `xor.b64` | accepted (interp) | bitwise |
| `add.s32`, `mul.lo.s32` | accepted (interp) | wrapping, 32 bits; `sub.s32` and others: rejected |
| `max.s32` | accepted (interp) | signed maximum |
| `mad.lo.s32`, `mad.lo.s64` | accepted (interp) | the low half of the product plus the addend, wrapping; `mad.hi`, `mad.wide`: rejected |
| `cvt.u64.u32` | accepted (interp) | zero extension |
| `cvt.u32.u64` | accepted (interp) | the low 32 bits; the conformance programs use it to observe 64-bit results |
| `setp.le.u64`, `setp.lt.u64`, `setp.ge.u64`, `setp.le.s64`, `setp.eq.b64`, `setp.ne.b64` | accepted (interp) | integer comparisons to a predicate |
| `mov.u32 d, imm` / `mov.b32 d, imm` / `mov.b16 d, imm` | accepted (interp) | |
| other integer instructions and type suffixes | rejected | outside the slice |

### Moves, packing, memory

| Instruction | Verdict | Meaning, notes |
|---|---|---|
| `ld.param.b64 d, [P+off]` | accepted (interp) | 8 bytes of parameter `P` at `off` (little endian); `ld.param.{u64,b32,u32,s32,f32}` on a scalar parameter: accepted (interp) |
| `mov.b32 {h0, h1}, r` | accepted (interp) | unpack: `h0` the low 16 bits of `r`, `h1` the high 16; `h0` and `h1` the same register: rejected (the PTX ISA, "Vectors as Operands": a destination vector's elements must be unique, else the behavior is undefined) |
| `mov.b32 d, {lo, hi}` | accepted (interp) | pack: `lo` the low 16 bits of `d`, `hi` the high 16 |
| `mov.b64 {lo, hi}, r` | accepted (interp) | unpack: `lo` the low 32 bits of `r`, `hi` the high 32; either may be the sink `_`, not both; the same register twice: rejected |
| `selp.b16 d, a, b, p` | accepted (interp) | registers only |
| `ld.global.b16`, `ld.global.b32`, `ld.global.b64 d, [r]` | accepted (interp) | 2, 4 or 8 bytes at `r` (little endian), aligned to their size and inside one allocation, else `ub`; an offset `[r+imm]`, `.u16` and other types: rejected |
| `st.global.b16 [r], h` | accepted (interp) | 2 bytes, as above |
| `ld.global.v4.b32 {a, b, c, d}, [r]` | accepted (interp) | 16 bytes at `r`, which must be 16-byte aligned and inside one allocation, else `ub`; a register repeated among `a, b, c, d`: rejected (as for `mov.b32 {h0, h1}`) |
| `st.global.v4.b32 [r], {a, b, c, d}` | accepted (interp) | as above |
| `st.global.b32 [r+off], v` | accepted (interp) | |
| `cvta.to.global.u64` | accepted (interp) | |
| other `ld`/`st` spaces, widths, cache or eviction qualifiers; `ld.global.nc`, `prefetch`, `atom`, `red`, `cp.async`, `bar`, `membar`, `fence` | rejected | outside the slice |

### Floating point

| Instruction | Verdict | Meaning, notes |
|---|---|---|
| `add.f32`, `sub.f32`, `mul.f32` | accepted (interp) | without a rounding modifier: may be fused with a product (README, "Contraction") |
| `add.rn.f32`, `sub.rn.f32`, `mul.rn.f32` | accepted (interp) | never fused |
| `fma.rn.f32` | accepted (interp) | rounded once to nearest even |
| `fma.rm.f32` | accepted (interp) | rounded once toward −∞ |
| `neg.f32` | accepted (interp) | flips the sign bit; a NaN gives an unspecified NaN (the PTX ISA, "neg") |
| `abs.f32` | accepted (interp) | clears the sign bit, subnormals kept; a NaN gives an unspecified NaN (the PTX ISA, "abs") |
| `rcp.rn.f32` | accepted (interp) | IEEE `1/a` rounded to nearest even |
| `cvt.sat.f32.f32` | accepted (interp) | clamp to `[0, 1]`; NaN gives `+0` (the PTX ISA, "Saturation modifier") |
| `ex2.approx.ftz.f32` | accepted (interp) | not specified bit for bit (the PTX ISA documents only a 2-ulp bound): a **parameter** of the semantics, a function on the flushed input; the documented special values (`±0 → 1`, `+inf → +inf`, `-inf → +0`, NaN → NaN) and subnormal flushing are checked by the oracle |
| `setp.{eq,ne,lt,le,gt,ge}.f32` | accepted (interp) | ordered comparisons, false on NaN |
| `setp.nan.f32` | accepted (interp) | true when either operand is a NaN; `setp.num` and the unordered `equ`, ...: rejected |
| `selp.f32` (and `.b32`, `.u32`, `.s32`) | accepted (interp) | |
| `cvt.f32.bf16` | accepted (interp) | exact widening; a NaN gives an unspecified NaN (the PTX ISA, "cvt") |
| `cvt.rn.bf16.f32 d, a` | accepted (interp) | `a` rounded to bf16, nearest even; a NaN gives an unspecified NaN; `.relu`, `.satfinite`: rejected |
| `cvt.rs.satfinite.bf16x2.f32 d, a, b, rbits` | accepted (interp) | stochastic rounding (the PTX ISA, "cvt", `.rs`): `a` into the high half with the random bits `rbits[31:16]`, `b` into the low half with `rbits[15:0]`; each rounds away from zero exactly when its 16 discarded bits plus the random bits carry out. `.satfinite`: a magnitude above bf16's largest finite value (infinities included) gives that value with the input's sign; a NaN gives an unspecified NaN. `rbits` must be a register; without `.satfinite`, or with `.relu`: rejected. Needs `sm_100a`/`sm_103a`: only the pinned GPU gives evidence for it |
| `cvt.rn.bf16x2.f32 d, a, b` | accepted (interp) | `a` rounded to bf16 in the high half of `d`, `b` in the low half, nearest even; a NaN gives an unspecified NaN (only `.relu`, rejected, makes it canonical) |
| `setp.gt.bf16` | accepted (interp) | ordered bf16 comparison, false on NaN; needs `sm_90` or later (the PTX ISA, half-precision "setp"), so a pre-check on an older GPU cannot load it (`ASM-FAIL`) and only the pinned GPU gives evidence for it |
| `abs.bf16` | accepted (interp) | clears the sign bit; a NaN gives an unspecified NaN (the PTX ISA, half-precision "abs") |
| `.ftz` or `.sat` on any other instruction; `ex2` without `.ftz`; `rcp.approx`, `sqrt`, `rsqrt`, `lg2`, `sin`, `cos`, `tanh`; `div`; other rounding modifiers (`.rz`, `.rp`) or types (`.f16`, `.f64`, `.bf16x2` arithmetic); `min`/`max` on floats; `testp`; `copysign` | rejected | outside the slice |

### Inline assembly

NVVM marks inline assembly with `// begin inline asm` / `// end inline asm` comments;
the instructions between them are classified like any other.

## Launch

A launch is a grid of blocks of threads (`x` dimension only) over a global memory of
disjoint allocations (inputs and outputs). Threads have no shared memory, barrier or
atomic in the slice, so the launch runs each thread to completion in turn; it is `ub`
if a thread writes a byte that another thread reads or writes (the conflict check),
since the order would then be observable.
