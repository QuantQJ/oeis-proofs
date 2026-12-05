# Six more exact records for three square roots, A395622

**The next six terms after 2253 are 2782, 4641, 5954, 9288, 12324 and 18577.** The computation exhausts all distinct positive nonsquares $a<b<c\le25000$ and proves that these are exactly the new record indices through 25000.

M. F. Hasler defined the sequence, and Sean A. Irvine supplied terms 16 through 18, ending with 2253. The OEIS data and published table stop at index 18. Searches by identifier, computed values, and witnesses found no earlier publication of these six terms as of December 4, 2026. [A395622](https://oeis.org/A395622) · [Published table](https://oeis.org/A395622/b395622.txt)

| Index | New term $c$ | Witness $a$ | Witness $b$ | Distance numerator on the $2^{60}$ grid |
|---:|---:|---:|---:|---:|
| 19 | 2782 | 1281 | 2067 | 15962565 |
| 20 | 4641 | 4384 | 4444 | 14271118 |
| 21 | 5954 | 2180 | 3739 | 1722828 |
| 22 | 9288 | 3542 | 5200 | 127753 |
| 23 | 12324 | 3357 | 9225 | 38004 |
| 24 | 18577 | 3619 | 9711 | 11892 |

The true distance of each witness from the nearest integer differs from the final column divided by $2^{60}$ by less than $3/2^{60}$.

## Exhaustion and error bounds

Set $Q=2^{60}$. Compute $f_j=\lfloor Q\sqrt{j}\rfloor\bmod Q$ by integer square root for each nonsquare $j$. At fixed $c$, sort all previous residues and minimize the distance of $f_a+f_b+f_c$ to the multiples $0,Q,2Q,3Q$, with $a,b$ distinct. For the first and last targets the minimum uses the two smallest or two largest residues. For each interior target, start at the two ends of the sorted list. If the current pair sum is below the target, pairing its lower endpoint with anything else still available can only decrease that sum. Discard the lower endpoint after evaluating the pair. Otherwise discard the upper endpoint by the symmetric argument. This computes the global minimum in linear time per target per $c$ and tests every eligible pair implicitly.

Rounding three summands down changes their total by less than three grid units. Distance to the nearest multiple of $Q$ is 1-Lipschitz, and the same three-unit error bound survives taking a minimum. The program compares each row minimum with the running global minimum, stopping if the two grid distances differ by at most 6. The run through 25000 encounters no ambiguous comparison. Every recorded witness is therefore closer to an integer than any eligible triple at a smaller index. This argument requires no floating-point arithmetic.

## Replay

From this directory run

```sh
c++ -O3 -std=c++17 verify.cpp -o /tmp/a395622-verify
python3 roots.py 25000 | /tmp/a395622-verify > /tmp/a395622-records
diff -u records.txt /tmp/a395622-records
python3 independent.py
```

The separate Python program uses a $2^{100}$ grid. It fixes one summand at a time and searches for the other by binary search on a circle, independently reproducing the first new record through 2782.
