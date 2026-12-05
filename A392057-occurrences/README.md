# Seven occurrences of 2 in A392057

Alex Ratushnyak asks whether this sequence has more than four occurrences of 2. **Yes. The fifth occurs at index 2^59, the sixth at 2^63 and the seventh at 2^505.** The exponents of all such indices up to and including 2^505 are 1, 6, 13, 15, 59, 63 and 505. [Question and definition](https://oeis.org/A392057)

Write w for binary Hamming weight. The sequence starts at a(0)=0 and obeys a(n)=w(n)+w(a(n−1)). All positive-index terms are positive. At n≥2, the value 2 thus requires w(n)=1, so only powers of two need examination. The value at n=1 is 1.

Fix m≥1 and N=2^m. For n≤N, a(n)≤2m+2. Indeed w(n)≤m for 1≤n≤N, and any integer x≤2m+2 has at most m+2 binary digits since 2m+2<2^(m+2). This gives the assertion by induction from a(0)=0.

For N≤512 start at index 0 with the singleton {0}. Otherwise start at N−512 with the set of every integer from 0 to 2m+2. On advancing to j replace the set by all w(j)+w(x) with x in the previous set. This set always contains a(j) even though the initial set allows impossible values. For every m up to 505 it is a singleton at N, checked explicitly with integers. The checker asserts that condition at every exponent, so an unresolved possibility cannot be silently omitted. The case m=0 is evaluated directly. Run python3 check.py.

Alois P. Heinz tabulated values through 65536. The conclusion concerns subsequent occurrences and their order. The source's separate infinitude question remains open. Searches for the identifier and subsequent powers in the public literature, GitHub and the local proof corpus did not locate an earlier answer in the sources examined.
