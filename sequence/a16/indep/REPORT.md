# Second, independently written program for the a(16) = 607 lower bound

Written from the mathematical description only (a12/PROOF.md, a16/PROOF.md); the original sources cfcert16.c and
post16.gp were not consulted when indep16.c and small.gp were written. Outputs were compared only afterwards.

| | independent run | original |
|---|---|---|
| D0 values | 4096 | 4096 |
| dead (Y1 has a prime factor > 601) | 3987 | 3987 |
| small (treated exactly) | 109 | 109 |
| undecided | 0 | 0 |
| total continued-fraction steps | 126,570,410,581 | 1.27e11 |
| longest period | 12,088,072,844 | 12,088,072,844 |
| largest log2 of smooth part | 58.543 | 58.5 |

- Classification identical for all 4096 D0; period length identical for all 3987 dead D0; log2 S agrees to the
  printed digit for all of them; set of small D0 identical.
- Small cases (all solutions up to index 310): the same 11 candidates v as the original scan
  (31, 499999, 97, 127, 449, 577, 21631, 28321, 135199, 32902271, 1962385951), plus the trivial v = 1 from D0 = 2,
  which the original scan skips (v > 1). None equals T_8(x), x >= 2.
- Dead verdicts use S < 2^119 < 2^120 <= q_n <= Y1 with q_n computed exactly (margin > 61 bits); the Fibonacci
  bound alone would also suffice. Zero residues modulo p^e are never read as exact valuations.
- Validation: 73/73 agreement with PARI quadunit (period, parity, full smooth factorisation of Y1); self-check
  p^2 - D0 q^2 = (-1)^L modulo all 110 prime powers on every dead D0; positive control finds v = 18817 = T_8(2) at
  D0 = 2*31*607 when 607 is allowed.
- Structure differs from the original: batched 2x2 matrix products, denominators only with Y1 = 2 p q for odd
  periods, division-free state recurrence. Wall time 305 s on 10 processes.
- Not machine-checked: the classical continued-fraction facts, the C compiler, PARI for the small cases.

Reproduce:
    clang -O3 -Wall -o indep16 indep16.c
    for r in 0 1 2 3 4 5 6 7 8 9; do nice -n 10 ./indep16 $r 10 > run/out_$r.txt & done; wait
    grep -h '^D' run/out_*.txt | awk '$5=="SMALL"{print $2}' | sort -n > small_indep.txt
    echo 'foreach(readvec("small_indep.txt"), D, foreach(scan(D,601,310), e, print(e)))' | gp -q small.gp
