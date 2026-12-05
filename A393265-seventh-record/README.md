# The seventh record for the least preimage of Euler's totient

For a totient value a let ℓ(a) be the least positive n satisfying φ(n)=a. The seventh record input in Jud McCranie's sequence A393265 is **575651577856**, with least preimage **1177105133055**. In the entire interval 387383296<a≤575651577856 this is the unique totient value with ℓ(a)/a greater than the sixth record, 791597265/387383296. The new ratio is 4580175615/2239889408, approximately 2.0448222124902338.

The input factors as 2¹⁷·23·257·743. Its least preimage factors as 3·5·17·47·257²·1487. Thus its totient is the asserted input by direct multiplication. The minimality and exclusion of all earlier possible record values are established below.

## Exact exclusion argument

Fix the interval's upper endpoint U and rational threshold B. Every totient a>1 is even. Since 2³⁹≤U<2⁴⁰, it suffices to consider X=v₂(a) from 1 to 39. Suppose n is the least preimage of an a with ℓ(a)/a>B. Every stage of the following argument selects whole prime powers of n, so the product s of the selected factors is coprime to their complementary product M.

Start with either s=1 for odd n or s=2ᵛ for even n. An even least preimage with a>1 cannot have v=1, since division by 2 would then preserve its totient. Thus the complete set of even roots has 2≤v≤X+1. Set A=φ(s) and b=X−v₂(A). The complementary prime powers are odd. Each contributes at least one factor of 2 to φ(M), so M has at most b distinct prime divisors.

Compute m=ℓ(A). If m<s and M were coprime to m, the smaller integer mM would have exactly the same totient as sM. Therefore some complementary prime divides m. It suffices to branch on those prime divisors of m that do not divide s.

If m=s and b>0, let q be the smallest prime dividing M. The ratio satisfies

    ℓ(a)/a = (s/A)·∏_{p|M} p/(p−1) ≤ (s/A)·(q/(q−1))^b.

Consequently q is bounded above by the largest integer t within the height bound for which (s/A)·(t/(t−1))^b>B. The expression decreases with t, so integer bisection determines the cutoff exactly. If s/A≥B the height bound alone suffices. The verifier includes primes from this range and the prime divisors of m. Every prime p selected for extension must satisfy p−1≤U/A. For each such p coprime to s, every e≥1 with A(p−1)p^(e−1)≤U and v₂(p−1)≤b is included. The successor has s replaced by sp^e, A multiplied by (p−1)p^(e−1), and budget b−v₂(p−1).

The budget strictly decreases on each extension. At b=0 the only possible complementary factor is 1. For each leaf in range whose raw ratio is greater than B, compute its exact least preimage and retain the leaf only if it equals s. Different orders of adding prime powers lead to the same s, A, and remaining budget for a fixed X, so discarding repeated s is valid. Induction on the budget now proves that every genuine record above B in the specified interval appears in the output.

## How minimality is checked

For a given A, every prime p in a preimage satisfies p−1|A. The verifier lists all primes d+1 with d|A using PARI's proven primality test. It recursively chooses prime powers in descending order of base, retaining every p^e for which (p−1)p^(e−1) divides the remaining totient. A single factor 2 has no place in a least preimage for A>1. The search permits all larger powers of 2. For A=1 the least preimage is 1. For A>1 a prime A+1 is automatically the least preimage, since φ(n)≤n−1.

If the current multiplier is z and the remaining totient is r, every completion is at least zr. A supplied upper witness always has the target totient and may be used to prune a branch when zr is already at least the best witness. Exploration over every remaining permitted prime power proves the returned minimum. The verifier also checks both endpoint totients and their least preimages directly. Integer and rational comparisons are exact throughout.

## Reproduction and cross-check

Run the following in this directory with PARI/GP on the command path.

    gp -s 768M -fq verify_record.gp > replay.log
    cmp replay.log seventh.log
    python3 first-six.py

The standalone verifier requires no data files. It reports one row per 2-adic valuation and a final RESULT row. The 39 rows cover 2,722,855 distinct pairs (X,s), counting a partial product once per 2-adic valuation. Only the row with X=17 contains a hit. The separate first-six verification starts at 1 and reconstructs all earlier record inputs under their successive thresholds, so the exclusion is independent of the OEIS-reported search floor. [Standalone verifier](verify_record.gp) · [Full replay](seventh.log) · [Six earlier records](first-six.log)

A separately implemented C++ dynamic program checked every integer of valuation 15 through 39 in the interval. For a=2^X h it searched for explicit small prime-bearing preimages that fill every sufficiently large X, then computed a least preimage or an empty fiber for each remaining exponent by processing all possible odd prime powers, with the choices for each base applied only once. The FULL_DP switch disables both the restricted odd-part theorem and the prime-factor upper-bound filter. For primality the program factors each shifted candidate minus one completely, then checks modular witnesses for Lucas' criterion, or rejects the candidate by a compositeness witness. Of 17,555,670 candidate heights, 13,569,903 received explicit witnesses below the record ratio and 3,985,767 had their inverse fibers computed directly. Of the latter, 2,600,954 were nonempty. The sole exceedance was the asserted seventh input. [Independent native implementation](census.cpp) · [Independent output](independent-high.log)

    c++ -std=c++17 -O3 census.cpp -o census
    FULL_DP=1 python3 high.py 15 39

The two pruning inequalities also have supporting Lean 4.35 proofs. The finite exclusion is a computer-assisted theorem verified by the PARI program. [Lean lemmas](RecordPrefix.lean) · [Kernel axiom output](lean-prefix.log)

## Publication check

The OEIS entry and its b-file listed six terms when checked on December 3, 2026. McCranie had already identified the first six. The entry reports that no further term occurs below 1.2·10¹¹. An October computational report supplied a known upper bound of 3,300,496,590,848 and an example with ratio larger than the present seventh ratio at a much larger height. This result identifies the next record in order of totient value. An exact-string check found no copy of this input, its least preimage or the rounded ratio in the 82 files under the earlier report’s public verification directory that were below two megabytes, including its July report. This is a bounded priority check. The general unbounded-ratio question remains open. [OEIS A393265](https://oeis.org/A393265) · [OEIS b-file](https://oeis.org/A393265/b393265.txt) · [Earlier computational report](https://erdosproblemaday.com/day/51-a-no-answer-needs-smooth-shifted-primes) · [Erdős problem 51](https://www.erdosproblems.com/51)
