# a(16) = 607

Same method as `../a12/PROOF.md` (Lehmer's 1964 method). Computer-assisted, unconditional. The computation was reproduced by an independently written program (`indep/REPORT.md`): same
verdict, period length and smooth part for all 4096 equations, same 11 candidates.

Upper bound: x1 = 2, D = 3. T_16(2) = 2n+1 with n = 2^8 * 3 * 7^2 * 97^2 and n+1 = 31^2 * 607^2.

Lower bound: a power-16 pair is (x_8^2 - 1, x_8^2) with x_8 = 2*x_4^2 - 1, so (v, v+1) = (x_8, 2*x_4^2) is a
smooth pair. A prime q dividing v = T_8(x_1) satisfies q = +-1 (mod 32). Below 607 these are
31, 97, 127, 191, 193, 223, 257, 353, 383, 449, 479, 577: twelve primes, 4096 equations X^2 - D0*Y^2 = 1,
D0 = 2 * (subset product).

- 3987 certified dead by `cfcert16.c` (least Y has a prime factor > 601). 1.27e11 continued-fraction steps,
  longest period 12,088,072,844, largest 601-smooth part of Y below 2^58.5.
- 109 with period-end convergent denominator below 2^120 (least solution up to 2^158 for odd periods; treated exactly): `post16.gp` checks all powers up to 310 (Lehmer's bound: 301).
  11 candidates v; none equals T_8(x) for an integer x >= 2.
- 0 undecided.

Checks: certifier agrees with PARI's explicit unit on 49 sample equations; with the bound raised to 607,
post16.gp finds D0 = 2*31*607, v = 18817 = T_8(2).

Reproduce: as in a12 with cfcert16 / post16.gp (about 25 minutes on 10 cores).
