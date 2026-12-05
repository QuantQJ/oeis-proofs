# The fourth term common to A402837 and A080259

Michael De Vlieger asked on November 30, 2026 for the term after 4032 in the intersection of Zhicheng Wei's weak factorization records and the numbers with nonprimorial radical. The answer is **70,761,600**. [Dated problem statement](https://github.com/oeis/oeisdata/blob/69300b2bf22e51f574b763b527edd1b8f7a8fde7/seq/A402/A402837.seq) · [Definition of A080259](https://oeis.org/A080259)

Write F(n) for the number of unordered factorizations of n into integers greater than one including the singleton. For n>1 the proper count is F(n)−1. A weak record matches or exceeds all earlier counts. The exact common terms through 70,761,600 and their proper counts are

| Integer | Proper factorizations |
|---:|---:|
| 3 | 0 |
| 2,016 | 170 |
| 4,032 | 288 |
| 70,761,600 | 525,029 |

The last integer is 2⁷ 3⁵ 5² 7 13. Its prime support omits 11. It ties the count of 59,875,200, which has the same exponents with 11 in place of 13.

## Exhaustive proof

Start with W(1)=1 (the empty product) and W(n)=0 otherwise. Introduce each allowable factor d from 2 through the bound B. For k from 1 through floor(B/d), in increasing order, add W(k) to W(dk). Every newly counted product contains d. Removing one d gives a unique factorization of k using factors at most d, already present when k is read. Every earlier product of dk omits d. Induction therefore gives W(n)=F(n) for each n through B, including repetitions without regard to ordering. The C++ checker uses exact integer addition with an overflow check, tests the weak-record inequality, and checks whether a prime smaller than the greatest prime divisor is missing. [Exhaustive checker](exhaust.cpp)

## Independent proof by exponent patterns

Relabeling primes gives a bijection of unordered factorizations for any two numbers with the same multiset of exponents. For exponents e₁≥⋯≥eₖ the smallest representative is C=2^e₁ 3^e₂ ⋯ pₖ^eₖ. Replacing primes by smaller primes and assigning the largest exponent to the smallest prime can only decrease the product. Consequently every strict record occurs at a smallest representative. Any weak record belongs to a pattern that is already a weak record at C. Its final possible position is immediately before the next strict record, or B if the next strict record is beyond B.

The Python checker enumerates the nonincreasing exponent lists with C≤B. It counts factorizations by choosing the least factor d≤√n, recursively requiring the remaining factors to be at least d, and adding the singleton. For each eligible pattern it enumerates every support and exponent assignment in the interval just described. This finite search is exhaustive because for largest prime q the product is at least 2^e₁ ⋯ pₖ₋₁^eₖ₋₁ q^eₖ. Both checkers produce the four lines above without using a table of records as input. [Independent checker](check_signatures.py) · [Replay record](verification.json)

## Suggested OEIS comment

The next term in the intersection with A080259 is 70761600 = 2^7 * 3^5 * 5^2 * 7 * 13. It has 525029 proper factorizations. Exhaustively counting unordered factorizations through 70761600 gives exactly 3, 2016, 4032, and 70761600 as weak records with nonprimorial radical.

The existing strict-record table helped identify the candidate. The weak-record test and the exclusion of intervening terms were computed independently of that table. The entry, its linked table, a search for the two sequence numbers together, and a search for the candidate with the named problem yielded no earlier answer to De Vlieger's question as of December 4, 2026. [Strict-record table](https://oeis.org/A033833/b033833.txt) · [Previously tabulated weak records](https://oeis.org/A402837/b402837.txt)
