# PTX divergences

Every disagreement found so far between the semantics (with the frontend) and the pinned
PTX: program, both outcomes, cause, fix. **No run on the pinned GPU yet**
(`README.md`, "Evidence status"), so nothing here comes from the oracle. The entries
below come from reading the PTX ISA against the semantics.

## Open: assumptions the ISA does not state (to be settled by the oracle)

- **Byte order.** The ISA does not say that memory is little endian; `ld.global.v4`,
  `st.global` and `ld.param` assume it. Every program with a vector access tests it.
- **`cvta.to.global` is the identity.** The ISA defines generic addressing through
  address windows; the semantics takes a global address and its generic form to be the
  same number. `vec_mem.ptx` and every program that converts a parameter test it.
- **Contraction is fusion into an FMA only.** The ISA allows unmodified `add`/`sub`/`mul`
  to be "optimized aggressively", naming mul/add fusion as an example. The semantics
  models that example (a choice), nothing else; any other freedom the code generator
  takes would be a divergence on `contraction.ptx` or `exp_pipeline.ptx`.
- **`cvt.sat.f32.f32` of −0.** "Limits the result to [0.0, 1.0]" does not say whether
  −0 becomes +0, which is what the semantics does. `cmp_selp_sat.ptx` tests it.
- **Launch limits.** The driver refuses a block of 0 or more than 1024 threads and a grid
  of 0 or more than 2³¹−1 blocks; the interpreter runs such launches (`%ctaid` wraps at
  2³²). No conformance program launches outside the limits; a kernel's `.reqntid` pins
  its block size.

## Found while building the slice

### 1. NaN results were fixed values (semantics)

- Programs: `f32_arith.ptx`, `bf16_conv.ptx`, `cmp_selp_sat.ptx` (their NaN lanes).
- Outcomes: no GPU run. The semantics returned `0x7FFFFFFF` for every `f32` NaN result,
  flipped the sign of a NaN in `neg.f32`, cleared it in `abs.bf16`, kept the payload in
  `cvt.f32.bf16` and returned `0x7FFF` in `cvt.rn.bf16x2.f32`. The documentation
  attributed these to the ISA.
- Cause: a misreading. The ISA says "Single-precision instructions return an unspecified
  NaN" and programs "should not rely on the specific single-precision NaNs"; `neg`,
  half-precision `abs` and `cvt` say the same of NaN inputs; only `.relu` makes
  `cvt.rn.bf16x2` canonical.
- Fix: the NaN is a parameter of the semantics, `Env.nan op args`; proofs hold for every
  choice, and the difftest compares the words a program declares floating-point
  (`fmt=`) up to NaN-ness.

### 2. Repeated registers in a destination vector were translated (frontend)

- Programs: `reject/ld_v4_dup_dest.ptx` (`ld.global.v4.b32 {%r1, %r2, %r1, %r3}`),
  `reject/unpack_dup_dest.ptx` (`mov.b32 {%rs1, %rs1}, %r1`).
- Outcomes: both were translated, the last write winning; the ISA says a destination
  vector's elements "must be unique, otherwise behavior is undefined".
- Fix: the frontend rejects them (`vector destination ... with a repeated element`).

### 3. `setp.gt.bf16` cannot be checked on a pre-Hopper GPU (evidence)

- Program: `bf16_setp.ptx`.
- Outcomes: the ISA requires `sm_90` or later for half-precision `setp`, so an `sm_80`
  pre-check cannot load the program (`ASM-FAIL`, no evidence either way).
- Fix: recorded in `Frontend/FEATURES.md`; only the pinned GPU can give evidence for it.
