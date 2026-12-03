# Φ₇: source, theorem scope, and reproducibility

This page identifies the artifacts for James C. Kerr's two Φ₇ preprints and distinguishes the formal reduction from the proposed counting theorem. The `oeis-proofs` repository is a separate project; its four OEIS Lean files are not the source of the Φ₇ formalization.

## The published artifacts

| Artifact | Record | Direct files |
| --- | --- | --- |
| Number-theory proof candidate, v0.1.0-alpha | [10.5281/zenodo.24769074](https://doi.org/10.5281/zenodo.24769074) | [Paper PDF](https://zenodo.org/records/24769074/files/prime-square-divisors.pdf?download=1); [LaTeX, arithmetic checkers, and audit notes](https://zenodo.org/records/24769074/files/phi7-prime-square-paper-source-v0.1.0-alpha.zip?download=1) |
| Lean arithmetic-to-chart formalization, v0.1.0-alpha | [10.5281/zenodo.24769092](https://doi.org/10.5281/zenodo.24769092) | [Paper PDF](https://zenodo.org/records/24769092/files/lean-arithmetic-to-chart.pdf?download=1); [Complete Lean source archive](https://zenodo.org/records/24769092/files/phi7-lean-artifact-v0.1.0-alpha.zip?download=1) |

The Zenodo records are published, not merely reserved identifiers. The four downloaded files were checked against the checksums returned by Zenodo's public API on 3 December 2026 UTC. The Lean archive's SHA256SUMS manifest also verified successfully for all 160 listed files.

If a search interface cannot retrieve the DOI landing pages, the public metadata endpoints are [record 24769074](https://zenodo.org/api/records/24769074) and [record 24769092](https://zenodo.org/api/records/24769092). These expose the exact file names, checksums, and download URLs. Failure of a particular search interface to retrieve a record does not establish that its files are absent.

## What is—and is not—proved in Lean

The principal endpoint is:

```text
CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart
```

In mathematical terms, there exists one real constant C > 0 such that for every prime p ≠ 7 and positive integer x with p² dividing Φ₇(x), the theorem constructs integral α, β in Q(ζ₇) and an index j with:

- x − ζ₇ = αβ² and |Norm(β)| = p;
- all six β coordinates bounded by C p^(1/6), with C independent of both p and x;
- a maximal nonzero β coordinate;
- membership of the normalized center in the stated fixed norm region;
- the exact normalized β-coordinate and α-ratio chart identities in the theorem type.

This is a quantified arithmetic-to-chart reduction. It is not a single computed example. The actual Lean type records all hypotheses and conventions, including field division for the α ratios.

| Claim or stage | Exact source/declaration | Verification boundary |
| --- | --- | --- |
| Prime-square divisibility gives integral factorization | `CandidateCyclotomicFreyFactorization.exists_factorization` | Formal component, with the prime and divisibility hypotheses in its type |
| One uniform balanced coefficient bound | `CandidateCyclotomicFreyFactorization.exists_uniform_balanced_factorization` | Formal component |
| Actual normalized chart endpoint | `CandidatePrimeSquareChartReduction.exists_uniform_prime_square_chart` | Principal formal theorem described above |
| Analytic determinant interface | `CandidateCyclotomicArithmeticDeterminant.arithmetic_normalized_det_bound_all_charts` | Formal component with explicit interface hypotheses; not the final counting theorem |
| Count has the intended prime-square membership condition | `CandidateTarget.mem_largePrimes` | Formal membership equivalence |
| Proposed power-saving bound | `CandidateTarget.CandidatePowerSaving` | **A definition of a proposition, not a proved theorem** |
| Generic curve index, resultant construction, Evertse–Silverman input, final arithmetic counting assembly | Number-theory paper and supporting prose | **Outside the complete Lean proof** |

The proposed bound is

```text
#{(x,p) : H < x ≤ 2H, p prime,
           p > H^(5/2 − 1/100000), p² | Φ₇(x)}
    ≪ H^(1 − 1/20000).
```

The paper states the real-height version. `CandidateTarget.CandidatePowerSaving` records a natural-height target. Neither is established as a final counting theorem by this Lean artifact. The published number-theory title explicitly says “A Proof Candidate,” and both published descriptions already disclose the formalization boundary. Neither record claims a proof of abc, the entire p > H tail, or squarefree density.

## How to reproduce the archived formal verification

The archive contains 63 `Candidate*.lean` modules, plus `lakefile.lean`. Thus a recursive count of all `.lean` files returns 64; that does not contradict the count of 63 proof modules. Its verifier registers 284 named axiom-audit targets. These counts are not novelty claims or a completion percentage.

Install Lean 4.35.0 using the archive's `lean-toolchain`. Mathlib is pinned to commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, with transitive dependencies recorded in `lake-manifest.json`. After extracting the source ZIP and entering `phi7-lean-artifact`:

```sh
# On macOS; GNU/Linux also supports: sha256sum -c SHA256SUMS
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify_candidate_lean.py --project . \
  --toolchain "$(lean --print-prefix)/bin" --jobs 2
python3 candidate_arithmetic_certificate.py
python3 candidate_det_check.py
```

**Use the verifier command above, not a bare `lake build`, as the v0.1.0-alpha verification entry point.** The archived Lake configuration declares the package and dependency but does not register the 63-module suite as a default library target. A successful bare `lake build` alone is therefore insufficient evidence. The supplied verifier explicitly compiles every registered module, orders local imports, checks compiler exit status, rejects warnings/errors, requires the expected distinct axiom reports, and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

Run the SHA256 check before the verifier: the verifier intentionally regenerates its logs and manifest. The path flags above avoid the author's machine-specific defaults. Read the final exit status and output; the presence of older logs is not evidence that a new run passed.

## Verification status and limits

The archived release evidence records a successful 63-module, 284-target verification. A fresh reproduction from the downloaded archive also completed successfully on 3 December 2026 UTC: **63 modules, 284 distinct named axiom reports, compiler/verifier exit 0**. Each compiled source hash was checked against the published ZIP. All reported dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`; the main endpoint is included. See the [fresh verification manifest](PHI7_VERIFICATION_2026-12-03.json) for every module hash, declaration, and axiom report.

This run used a fresh candidate object directory and reused the pinned official dependency cache. It did not rebuild all of Mathlib or test downloading every dependency on a clean machine. No proof source was changed to obtain this result.

Both exact arithmetic scripts were rerun successfully on 3 December 2026 UTC. They check dimensions, Taylor weights, denominator costs, resultant degree, and exponent budgets. They do not prove the generic-index argument, establish the external Diophantine theorem's applicability by kernel checking, or certify the final analytic counting argument.

The audit which could not retrieve these records correctly warned that a reduction is not a counting proof. Its “source not located” and “not tested” entries describe its own evidence limitations. The direct artifacts above resolve the source-location question; compilation and proof scope must still be assessed separately.

No external human peer review or comprehensive novelty certification is asserted. This source-and-scope review does not itself certify the complete ordinary-mathematics proof candidate. AI assistance, including OpenAI Codex, was used in preparation and checking, as disclosed in the original publications.
