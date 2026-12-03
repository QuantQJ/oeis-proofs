# a(12) = 167

**Statement.** Call a pair of consecutive integers (n, n+1) a *power-k pair* if, with X = 2n+1 and D the
squarefree part of X² − 1, X + Y√D is exactly the k-th power of the least solution of X² − DY² = 1.
The least prime p such that a p-smooth power-12 pair exists is 167.

Status: computer-assisted, unconditional (no GRH, no abc). The certifier was validated against PARI/GP on samples,
and the value is confirmed by Najman's published tables (see Checks).

## Upper bound

x₁ = 4, D = 15 (4² − 15·1² = 1, the least solution). The 12th power gives

    n   = 14177903040 = 2^6 · 3^5 · 5 · 7^2 · 61^2
    n+1 = 14177903041 = 23^2 · 31^2 · 167^2

so a(12) ≤ 167.

## Lower bound: no power-12 pair is 163-smooth

Let (x_j, y_j) be the j-th power of the least solution (x₁, y₁) of x² − Dy² = 1, and suppose the pair from
x₁₂ is P-smooth, i.e. D·y₁₂ is P-smooth.

1. x₁₂ = 2x₆² − 1, so n + 1 = x₆² and n = x₆² − 1 = D·y₆².  Since y₁₂ = 2x₆y₆ and y₆ = 2x₃y₃, both x₆
   and x₃ are P-smooth.
2. x₆ = 2x₃² − 1.  Put v = x₆, u = x₃.  Then **(v, v+1) = (v, 2u²) is itself a pair of consecutive
   P-smooth integers.**
3. If a prime q divides v then 2u² ≡ 1 (mod q), so 2 is a square mod q and **q ≡ ±1 (mod 8)**.
4. Hence the squarefree part of 4v(v+1) is D₀ = 2·(product of a set of primes q ≤ P, q ≡ ±1 mod 8), and
   2v + 1 is the X of some solution of X² − D₀Y² = 1 whose Y is P-smooth.
5. Every solution's Y is a multiple of the least solution's Y (call it Y₁).  So if Y₁ has a prime factor
   greater than P, D₀ gives nothing.  Otherwise the solution index is at most max(3, (P+1)/2) by Lehmer
   (1964, Theorem 1; D₀ = 2Δ is exactly Lehmer's form).

For P = 163 the primes ≡ ±1 (mod 8) are
7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 103, 113, 127, 137, 151 — sixteen primes, so 2^16 = 65536 values of D₀.

## The computation

Method credit: computing convergent denominators modulo prime powers and comparing the smooth part with a
Fibonacci lower bound from the period length is Lehmer's method (1964, Section 6). The certifier is an implementation of it.

`cfcert.c` runs the continued fraction of √D₀ over one full period with exact small-integer state and
carries the convergent denominators modulo p^e for all 38 primes p ≤ 163 (p^e < 2^32).

- **63,996 values of D₀: certified dead.**  The exact 163-smooth part S of Y₁ is read off from the residues
  (largest observed: S < 2^49.4), while Y₁ ≥ Fibonacci(L) for period length L and Y₁ > 2^120.  So Y₁ has a
  prime factor > 163.  Total 1.21 × 10^11 continued-fraction steps; longest period 2,909,048,368.
- **1,540 values of D₀: period-end convergent denominator below 2^120** (for odd periods the least solution Y₁ = 2pq is larger, up to 2^240; these cases are all treated exactly).  `post.gp` takes the exact unit from PARI's `quadunit`
  and checks every power up to 164 (more than Lehmer's bound of 82).  It finds 81 values v with v+1 = 2u²,
  v built from primes ≡ ±1 (mod 8), everything 163-smooth.  None of them equals T₆(x) = 32x⁶ − 48x⁴ + 18x² − 1
  for an integer x ≥ 2.
- **0 values undecided.**

Since v = x₆ = T₆(x₁) is required, no 163-smooth power-12 pair exists (nor any pair whose power is a
multiple of 12).

## Checks

- On a sample of 207 values of D₀ the certifier's smooth part of Y₁ equals the one computed from PARI's
  explicit unit, with no mismatch.
- Positive control: raising the bound to 167, `post.gp` finds D₀ = 2·23·31·167, v = 119071 = T₆(4).
- Consistent with the list of 348,865 pairs of consecutive 199-smooth integers (Mulder, Sterner, van Woerden,
  Zenodo 10.5281/zenodo.18234089, conjectured complete), where power 12 first occurs at 167.

- Independent confirmation from published tables: v = 2u² − 1 smooth means (2u)² − 2 is 200-smooth, and Najman's
  complete list of such x (Glasnik Mat. 45 (2010), errata applied; 537 values) contains exactly four cases of power
  8 or 12 that are 199-smooth: power 8 at limits 97 and 113, power 12 at limits 167 and 193 (`../najman/fromnajman.gp`).

## Reproduce

    clang -O3 -o cfcert cfcert.c
    for r in 0 1 2 3 4 5 6 7 8 9; do ./cfcert $r 10 > cert_$r.out & done; wait      # about 6 minutes on 10 cores
    grep -h "^S" cert_*.out | awk '{print $2}' | sort -n > small.txt
    # then in gp:  read("post.gp"); L=readvec("small.txt"); foreach(L,D, foreach(scan(D),c, if(c[4],print(c))))

The same argument with primes ≡ ±1 (mod 16) and 16 values of D₀ gives a(8) = 97 (`../a8.gp`).
