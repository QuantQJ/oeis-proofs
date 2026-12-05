# Four missing entries of A397799 and two restricted Egyptian-fraction lengths

**The four question marks in Amiram Eldar's published continuation of A397799 have values 49, 46, 103 and 41.** The related question about denominators with no factor below 7 also has a finite answer. Its greedy expansion ends at term 95. With no factor below 11 it ends at term 283.

| Entry or variant | Forbidden primes | Length |
|---|---|---:|
| A397799(24) | Odd primes through 89 | 49 |
| A397799(34) | Odd primes through 139 | 46 |
| A397799(38) | Odd primes through 163 | 103 |
| A397799(46) | Odd primes through 199 | 41 |
| A397798 variant, k = 4 | 2, 3, 5 | 95 |
| A397798 variant, k = 5 | 2, 3, 5, 7 | 283 |

Eldar introduced both sequences. For the 7-rough variant he reported that the 83rd denominator has 5,736,562,824 digits and left its termination open. The finite certificates here also settle the next 11-rough case. The question of termination for every roughness cutoff remains open. Public entry histories, searches by both IDs and by the denominator restrictions and computed lengths, and the local proof archive were checked on December 4, 2026. [A397799](https://oeis.org/A397799) · [A397798](https://oeis.org/A397798)

David Eppstein described modular computation of greedy residual numerators, including the loss of working precision under division, for the odd-denominator restriction in 1997. The present calculation applies that technique to Eldar’s primorial restrictions and supplies checkable traces for the six cases above. [Eppstein and Wagon, November 1997 correspondence](https://ics.uci.edu/~eppstein/numth/egypt/3-179.html)

## Why the certificates prove the exact lengths

Let $M$ be the product of the forbidden primes. If the remaining fraction is $A/B$ in lowest terms and the previous denominator is $h$, the greedy denominator $d$ is the least integer coprime to $M$ satisfying $d>h$ and $Ad\ge B$. Begin with $A=B=h=1$. A finite run of these choices is lexicographically earliest since any completed increasing expansion sharing the previous choices must obey the same necessary conditions at its next choice. Residual denominators are always coprime to $M$: subtracting an allowed unit fraction only introduces factors of its denominator.

The short initial segment is checked by exact fractions. Once $B/A>\max(h,2M)$, all later choices automatically exceed the previous denominator. Indeed, a complete block of $M$ integers beginning at $\lceil B/A\rceil$ includes an integer congruent to 1 modulo $M$, so $B/A\le d<B/A+M<2B/A$. When the residual is positive, its new reciprocal exceeds $d$ and $B/A$, proving the invariant by induction.

Write $j=Ad-B$. Choose the least $j\ge0$ congruent to $-B$ modulo $A$ for which $(B+j)/A$ is coprime to $M$. Testing all smaller eligible offsets is exact using $B\bmod AM$. A zero offset finishes the expansion. Otherwise the reduction factor and next residual are

$$
 g=\gcd(j,Bd),\qquad A'=j/g,\qquad B'=B(B+j)/(Ag).
$$

The value of $g$ is determined by $B\bmod Aj$. To evaluate $B'$ modulo any $m$, it suffices to know $B\bmod mAg$, because the numerator polynomial preserves congruences and $Ag$ divides its value exactly. The generator applies this observation backward through the list of earlier steps whenever it needs a residue. No large denominator from the tail needs to be materialized. When $A'=1$, the residual denominator itself is allowed and meets the monotonicity invariant, giving exactly one final term.

## Independent replay

Run `python3 verify.py` in this directory. The standard-library checker reads `certificates.json`. It recomputes the initial unit fractions and uses a single forward modular calculation for the rest. Its initial modulus is the least common multiple of all local test moduli times the product of all subsequent exact divisors $Ag$. After each update it divides the precision by that step's exact divisor. It checks each smaller candidate, the chosen candidate, the reduction factor and the first terminal state. A numerator greater than one at every intermediate tail step and a final numerator of one certify the exact stopping time.

Run `python3 generate.py` to reproduce the certificate file. The certificate method proves these six instances. It makes no general termination assumption.
