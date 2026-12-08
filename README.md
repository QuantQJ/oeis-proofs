# oeis-proofs

Proofs, counterexamples and programs for statements in the On-Line Encyclopedia of Integer Sequences (OEIS),
and one new sequence.

Author: James C. Kerr. Prepared with the assistance of Claude (Anthropic).

Archived on Zenodo: https://doi.org/10.5281/zenodo.24768494 (v1.0).

## Looking for the separate Φ₇ project?

The four OEIS Lean files below are not the Φ₇ formalization. Its source is archived with the [Lean arithmetic-to-chart preprint](https://doi.org/10.5281/zenodo.24769092): [download all 63 candidate modules and verification scripts](https://zenodo.org/records/24769092/files/phi7-lean-artifact-v0.1.0-alpha.zip?download=1).

Read [Φ₇ source, theorem scope, and reproduction instructions](PHI7_SOURCE_AND_SCOPE.md) for the exact theorem names and evidence. The companion [number-theory paper](https://doi.org/10.5281/zenodo.24769074) is a **proof candidate**. The formalized reduction does **not** prove its final power-saving counting bound or the abc conjecture.

## Contents

- `comments.md`: 85 comments on OEIS entries. Each proves a conjecture stated in the entry, gives a
  counterexample, corrects a statement, or points to where the statement is already proved.
- `sequence/`: a new sequence. a(n) is the least prime p such that some pair of consecutive p-smooth numbers
  x, x+1 arises from exactly the n-th power of the fundamental solution of its Pell equation in Størmer's method.
  It begins 2, 3, 7, 7, 41, 11, and a(8) = 97, a(10) = 59, a(12) = 167, a(16) = 607, a(18) = 73.
  - `ENTRY.txt`: the draft OEIS entry.
  - `a8.gp`, `a12/`, `a16/`: proofs of a(8) = 97, a(12) = 167, a(16) = 607 with the programs. `a16/indep/` is a
    second, independently written program for the a(16) computation.
  - `pell.gp`, `index_lists.py`, `oeis_prog.gp`, `najman/fromnajman.gp`: search and cross-check programs. They
    read the published lists of Luca and Najman, of Najman, and of Mulder, Sterner and van Woerden (links in
    `ENTRY.txt`), which are not copied here.
- `josephus/`: complete proofs of the eight recurrences and of the parity pattern for the two-direction
  Josephus problem (OEIS A325594, A165556), with a simulator and a checker.
- `smooth-conjectures/`: Hasler's bound for A002072 (for n >= 26) implies Clements's conjecture (A141399) and
  that A116486 has exactly 22 terms; unconditional ranges; programs.
- `lean/`: Lean 4 (Mathlib) files, standard axioms only.
  - `A069187.lean`: both directions of the characterization in A069187.
  - `ThreeLimit.lean`: n and n+1 are both of the form 2^a 3^b exactly for n = 1, 2, 3, 8.
  - `A343260.lean`: n^2 divides a(n) - V_n(1) for A343260, with V_n(1) of period 6.
  - `Counterexamples.lean`: the counterexamples for A298211, A067873 and A055040.
- `checks/`: numerical checks (PARI/GP and Python) for the items in `comments.md`.

- `2026-12-04-submission-index.md` and the `A39…`, `A40…`, `PIGAME-return-indices` directories: fifteen further proof
  packages for OEIS entries, with their programs and certificates.
- `lean/Hasler.lean`: a reduction of the tail of Hasler's bound for A002072.

## Lean project with isolated statements

`lean-verified/` is a separate Lake project (Lean 4.35.0, Mathlib only) with Lean proofs for 24 OEIS
entries: 18 proved in full and 6 in part, one of the six under an explicit hypothesis. Its
`Statements.lean` holds the definitions and statements without proofs, `Verify.lean` proves each of
them from the files in `Proofs/`, and `lean-verified/README.md` lists entry by entry what is proved
and what is not.

## Running

PARI/GP: `gp -q < checks/check7.gp`. Python 3 (mpmath for `check9.py`): `python3 checks/check8.py`.
Lean: Lean 4.35.0 with Mathlib, `lake env lean lean/A343260.lean`. C programs: `clang -O3`; see the PROOF.md files.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/oeis-proofs/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## License

Apache-2.0.
