# The only fixed points of A395562 are 1, 2 and 12

Michael De Vlieger asked whether his three observed fixed points continue beyond the published check through perfect powers of size 2^40. The following argument proves completeness at all heights. [Question and published examples](https://oeis.org/A395562) · [Underlying perfect powers](https://oeis.org/A001597)

Let x>1 be a perfect power and write x=b^g with g maximal. Then b is an integer greater than one which is not a perfect power, and g≥2. The sum of the distinct roots of x is the sum of x^(1/j) over the divisors j>1 of g. The index of x among the increasing perfect powers, with 1 first, is

    1 − Σ_{j=2}^L μ(j) (floor(x^(1/j))−1),       L=floor(log₂ x).

Indeed a number with maximal exponent h≥2 receives total weight −Σ_{j|h, j>1} μ(j)=1, by Möbius inversion. Nonpowers receive zero. Subtracting the root sum, the index-minus-value difference is

    Δ = 2−τ(g) + Σ_{j=2}^L c_j (floor(x^(1/j))−1),
    c_j = −μ(j) − [j divides g].

Every coefficient has magnitude at most two. The first nonzero coefficient occurs at some t≤6. If g is odd it is at 2. If g is even with 3 not dividing g, it is at 3. If 6 divides g and 4 divides g, it is at 4. If 6 divides g and neither 4 nor 5 divides g, it is at 5. In the remaining case 30 divides g and c₆=−2.

**Large values.** Suppose x≥2^640. The leading term has magnitude greater than or equal to x^(1/t)−2, while the combined magnitude of the constant and all subsequent terms is at most L+2L x^(1/(t+1)). Here τ(g)≤g≤L. Now

    x^(1/t) / x^(1/(t+1)) ≥ 2^(L/42) > 3L+4.

The last inequality holds at L=640 and remains true since 2^(L/42)/(3L+4) has positive logarithmic derivative there and thereafter. Thus the leading term dominates and Δ cannot vanish.

**Finite certificate.** For each possible g from 2 to 640, enclose every integer base b with 2≤b≤floor((2^640)^(1/g)) in intervals. For any interval [u,v], each quantity floor(b^(g/j))−1 lies between its values at u and v. Multiply these endpoint bounds by c_j, reversing the bounds if it is negative, then sum and add 2−τ(g). If zero is outside the resulting interval, every base in it is excluded. Bisect intervals that still contain zero until each is resolved or is a single base. At singletons keep only bases that are not perfect powers. Both programs finish with exactly (b,g)=(2,2),(3,4), corresponding to x=4,81 at indices 2,12. The separately defined term at index 1 is 1.

Run python3 verify.py and gp -fq exhaust.gp. The former uses integer Newton roots and explicit primality-free Möbius arithmetic. The latter uses PARI's independent integer roots, power testing and arithmetic functions. Both certify the same finite range. The classical perfect-power counting formula is used with its proof above. Prior-work searches by identifier, fixed-point question and root-sum formulation found De Vlieger's bounded check and no earlier all-height classification in the sources examined.
