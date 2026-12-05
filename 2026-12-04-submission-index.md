# Fifteen proof packages for OEIS editorial review

December 4, 2026. Fifteen proof packages prepared for OEIS entries, each with its proof and verification files.

The A399610 theorem passed Rocq compilation and rocqchk. Lean checks the four longer A394429 period families and the algebraic lemma for the golden-angle note. The other entries use written arguments, exact computations, or both.

| # | Entry | Proposed note | Proof and verification |
|---:|---|---|---|
| 1 | [A399610](https://oeis.org/A399610) | Infinitely many k satisfy both divisor-square conditions with both k−1 and k+1 composite. | [Full Rocq theorem and kernel replay](A399610-pell/README.md) |
| 2 | [A395562](https://oeis.org/A395562) | The only fixed points of the perfect-power root-sum sequence are 1, 2 and 12. | [All-height bound and two exact interval computations](A395562-fixed-points/README.md) |
| 3 | [A394429](https://oeis.org/A394429) | There are infinitely many cycles of each exact length from 7 through 12 and of lengths 14, 17, 21 and 26. | [Lengths 7–11](A394429-long-cycles/README.md) · [Length 12](A394429-long-cycles/PERIOD-12.md) · [Proof for the four longer lengths](A394429-long-cycles/ONE-EIGHT.md) · [Lean verification](A394429-long-cycles/OneEight.lean) |
| 4 | [A400252](https://oeis.org/A400252) | The strict record positions are 1, all positive powers of 2, and all powers of 3 from 27 onward. | [All-index proof and PARI check](A400252-records/README.md) |
| 5 | [A395621](https://oeis.org/A395621) | At every record index, exactly one smaller nonsquare improves the preceding two-root record. | [Rational separation and rigorous finite intervals](A395621-unique-record-partner/README.md) |
| 6 | [A396911](https://oeis.org/A396911) | Every point of the golden-angle spiral has distinct distances to all other points. Each nearest-neighbor step is uniquely determined. | [Proof using Gelfond–Schneider and a Lean algebraic lemma](A396911-no-ties/README.md) |
| 7 | [A394725](https://oeis.org/A394725) | Neither divisor-power condition implies the other. The witnesses are 22 and 80. | [Two elementary exclusion proofs and an exact integer checker](A394725-incomparable/README.md) |
| 8 | [A397799](https://oeis.org/A397799) / [A397798](https://oeis.org/A397798) | The four missing lengths in A397799 are 49, 46, 103 and 41. The 7-rough and 11-rough variants associated with A397798 end after 95 and 283 terms. | [Greedy-choice certificates and independent modular replay](A397799-greedy-certificates/README.md) |
| 9 | [A399514](https://oeis.org/A399514) / [A399512](https://oeis.org/A399512) | An exact double-factorial sum gives the first return to 16 from 4. From 2 the first return to 2 has a 28,489-digit index. | [Symbolic step count, literal-transition checks and full smaller index](PIGAME-return-indices/README.md) |
| 10 | [A392057](https://oeis.org/A392057) | The fifth, sixth and seventh occurrences of 2 are at 2^59, 2^63 and 2^505. | [All possibilities certified through 2^505](A392057-occurrences/README.md) |
| 11 | [A398602](https://oeis.org/A398602) | The first occurrence of 5 is 763,442. The published five-element example is unique through that bound. | [Two exhaustive integer clique searches](A398602-first-five/README.md) |
| 12 | [A401272](https://oeis.org/A401272) | The least odd term is 118,965, at index 239. | [Independent exhaustive subset checks](A401272-least-odd/README.md) |
| 13 | [A402837](https://oeis.org/A402837) / [A080259](https://oeis.org/A080259) | The fourth common term, following 3, 2016 and 4032, is 70,761,600. | [Independent factorization sieve and signature enumeration](A402837-intersection/PROOF.md) |
| 14 | [A395622](https://oeis.org/A395622) | The next six three-root records are 2782, 4641, 5954, 9288, 12324 and 18577. These exhaust the records after 2253 through 25000. | [Certified intervals throughout and independent replay of the first new term](A395622-three-root-records/README.md) |
| 15 | [A393265](https://oeis.org/A393265) | The seventh record input is 575,651,577,856. Its least totient preimage is 1,177,105,133,055. | [Proof and original certificates](A393265-seventh-record/README.md) · [Fresh replay](A393265-seventh-record/replay-20261204T164548Z.json) |

Pfoertner’s earlier A399610 example 29,057,286 already has two composite neighbors and belongs to the same progression 210t+6, with t=138,368. The proposed contribution is the proof of arbitrarily large examples. [Original entry and credited example](https://oeis.org/history/view?seq=A399610&v=25)

The manuscripts credit the sequence authors, prior witnesses, existing algorithms and earlier bounded checks. The literature search supports editorial review. It does not establish an exclusive priority claim.
