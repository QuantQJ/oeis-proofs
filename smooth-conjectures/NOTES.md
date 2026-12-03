# Three OEIS conjectures on consecutive smooth numbers: what is proved here

Notation. p_n = n-th prime, P(n) = p_1...p_n. a(n) = A002072(n) = largest k with k(k+1) p_n-smooth.
m(r) = A118478(r) = least m >= 1 with P(r) | m(m+1).

(H)  Hasler, A002072, 2015:      a(n) < 10^n / n for all n except n = 4.
(C)  Clements, A141399, 2026:    m(r) > a(r) for every r > 13.
(F)  A116486: "Is the sequence finite?"  (k and k+1 both with greatest prime factor <= ceil(log2) of themselves)

Each of the three needs an upper bound for a(n), for every n, far below what is known. Theorem 1 shows that (H),
for n >= 26, implies the other two.

## Theorem 1 (one conjecture implies the other two)

Suppose a(n) < 10^n/n for all n >= 26. Then
 (i)   m(r) > a(r) for every r > 13                      (Clements's conjecture);
 (ii)  A141399 has exactly 28 terms, the largest 633555;
 (iii) A116486 has exactly 22 terms, the largest 1611308699.

Proof.
Input L: the complete list of the 13374 pairs of consecutive 97-smooth numbers (Luca-Najman 2011 + erratum),
which gives a(n) for n <= 25 and all terms of both sequences with greatest prime factor <= 97.

(i)  14 <= r <= 25: m(r)(m(r)+1) = t*P(r) with t >= 1.  For every t <= a(r)(a(r)+1)/P(r), 4tP(r)+1 is not a
     square (datacheck.py), so m(r) > a(r).  Unconditional.
     26 <= r <= 62: put M = floor(10^r/r).  For every t <= M(M+1)/P(r) (3.3*10^11 values of t in all),
     4tP(r)+1 is a non-square modulo one of 44 primes (tsieve.c).  So m(r) > M >= a(r).
     63 <= r <= 260: M(M+1) < P(r) (tsize.py, exact integers), so m(r) > M.
     r >= 230: theta(x) > x(1 - 1/ln x) for x >= 41 (Rosser-Schoenfeld 1962) and p_r > r ln r (Rosser 1939) give
     ln P(r) > r ln r (1 - 1/ln(r ln r)) >= 4.675 r > 2 r ln 10, so P(r) > 10^(2r) > M(M+1).
(ii) A term k whose k(k+1) has exactly r prime factors has P(r) | k(k+1) and k(k+1) p_r-smooth, so
     m(r) <= k <= a(r).  By (i) this forces r <= 13, and L contains exactly 28 such k.
(iii) Let p_n be the greatest prime factor of k(k+1) for a term k.  Then p_n <= ceil(log2(k+1)), so
     k >= 2^(p_n - 1).  For n >= 26, 10^n/n <= 2^(p_n - 1): directly for n = 26, 27, and for n >= 28 because
     p_n > n ln n and ln n > log2(10).  So k >= 2^(p_n - 1) > a(n), impossible.  Hence n <= 25 and L contains
     exactly 22 such k.                                                                                  QED

## Unconditional statements

 U1. m(r) > a(r) for 14 <= r <= 25.
 U2. A116486 has exactly 22 terms with greatest prime factor <= 97 (the entry states <= 47).
 U3. A141399 has exactly 28 terms with greatest prime factor <= 97.
 U4. m(r) > 10^r/r for every r >= 26.  (Parts 26..62, 63..260, >= 230 of the proof of (i).)
 U5. a(n) < 10^n/n for n <= 25, n != 4; the closest case is n = 8 (ratio 0.949).

## Conditional on the completeness of the Zenodo list (10.5281/zenodo.18234089, pairs up to 199-smooth)

 Z1. a(n) < 10^n/n for 26 <= n <= 46.     Z2. m(r) > a(r) for 14 <= r <= 46.
 Z3. No further term of A116486 or A141399 with greatest prime factor <= 199.

## Why the full conjectures are out of reach

Each asks for ln a(n) < c * p_n for all n (c = 1/2 for (C) roughly, c = ln 2 for (F), about ln(10)/ln(n) for (H)).
On the data ln a(n) is about sqrt(p_n) * ln(p_n).  Proven bounds for a(n) are doubly exponential in n, and even
the abc conjecture only gives ln a(n) < (1 + eps) p_n, which is not enough for (C) or (F).

## Files

 tsieve.c      sieve: all t <= T for which 4tP(r)+1 can be a square (necessary condition mod 44 primes)
 tsize.py      sizes T(r); exact check M(M+1) < P(r) for 63 <= r <= 260
 datacheck.py  checks on the lists (U1, U2, U3, U5, Z1-Z3)
 sieve.out     output for r = 26..62: 327,575,375,135 values of t, no survivor
