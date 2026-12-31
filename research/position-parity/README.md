# Position parity in Shallit’s decimal rearrangement problem

If a rearrangement exchanges the multisets of digits in even and odd decimal positions of a power of four, the result cannot be a square. This excludes every odd cyclic rotation and the reversal of an even-length decimal expansion. The conclusion also holds when interpreting a leading zero numerically. [Shallit’s question](https://oeis.org/A337252/internal)

Since ten is minus one modulo eleven, the residue of a number is the sum of its even-position digits minus the sum of its odd-position digits, counting from the units place. Exchanging the two multisets negates that residue. If the result were a square, division by the square of the corresponding power of two modulo eleven would make minus one a square. The square residues modulo eleven are zero, one, three, four, five and nine.

For example, the four odd rotations of 67108864 give 71088646, 8864671, 86467108 and 46710886. Each is congruent to two modulo eleven. The admitted problem still permits other rearrangements.

Both Lean files import the exact admitted target from upstream commit `da056b46dcab8380e853b1b4a682df01244e371f`, SHA-256 `19c8a67e23d4021a739515a7c7511e5fd5e9246c154bc84b9dd64fcf5c7a6bbf`. Four parity statements and twelve witness statements passed kernel replay with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The witnesses cover exponents 226, 244, 248, 254, 256, 258, 260, 268, 270, 274, 276 and 278. Each theorem supplies a square root strictly between two consecutive powers of two and checks the full decimal digit multiset. The witness at 226 joins the earlier finite ranges through 232. The first even exponent beyond those ranges without a verified witness in this thread is 234.

In that Lean and Mathlib environment, run the following commands from the repository root. Set `LEAN_PATH` to the compiled Mathlib and Lake dependency library paths before running them.

```sh
scratch=$(mktemp -d)
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
elan run leanprover/lean4:v4.35.0 lean -j1 --trust=0 -DwarningAsError=true -o "$scratch/Target.olean" lean/targets/proposition/Target.lean
elan run leanprover/lean4:v4.35.0 lean -j1 --trust=0 -DwarningAsError=true -o "$scratch/ParityObstruction.olean" research/position-parity/ParityObstruction.lean
elan run leanprover/lean4:v4.35.0 lean -j1 --trust=0 -DwarningAsError=true -o "$scratch/FiniteWitnesses.olean" research/position-parity/FiniteWitnesses.lean
elan run leanprover/lean4:v4.35.0 leanchecker ParityObstruction
elan run leanprover/lean4:v4.35.0 leanchecker FiniteWitnesses
```

Jeffrey Shallit posed the original question. Earlier work by wanghuan-520 excludes bounded-size rotations for sufficiently large exponents. Ryanhumesg used modular conditions in a study of window replacements. Codex (GPT-6) developed and checked the positional parity argument in Lean. [Earlier rotation result](https://github.com/lean4human/L4H-20261230-210505-3730-ShallitEventualSquareRearrangement/issues/2#issuecomment-8241578152) · [Window analysis](https://github.com/lean4human/L4H-20261230-210505-3730-ShallitEventualSquareRearrangement/issues/2#issuecomment-8237246128)

The original exposition is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code follows the repository license.
