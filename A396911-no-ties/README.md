# No distance ties in the golden-angle spiral

Pontus von Brömssen asks whether several unvisited points can tie as nearest candidates in the walk of A396911. The answer is **no**. In fact, from any point of the infinite spiral the distances to all other points are distinct. [OEIS question](https://oeis.org/A396911)

**Proof.** Write θ=π(3−√5) for the golden angle, z=exp(iθ), and v_h=√h z^h. Choosing log(−1)=iπ gives z as a value of (−1) raised to the power 3−√5. The base is algebraic and different from zero and one. The exponent is algebraic and irrational. By Gelfond–Schneider, z is transcendental. It is transcendental over the algebraic numbers as well, by transitivity of algebraicity. [Gelfond–Schneider theorem](https://www.cambridge.org/core/books/abs/irrational-numbers/gelfondschneider-theorem/BEB195D155B5E21FC90467893CFBEE6E)

Fix h and choose distinct candidates j,k, both different from h. Since |z|=1, equality of squared distances would make z a root of the Laurent polynomial

    (j−k) − √(hj) (X^(h−j)+X^(j−h)) + √(hk) (X^(h−k)+X^(k−h)).

Its coefficients are algebraic. Its constant coefficient is j−k≠0, since none of the displayed exponents is zero. This also handles equal absolute index gaps and a candidate at the origin. Clearing negative powers yields a nonzero polynomial over the algebraic numbers with root z, a contradiction. Finally, |v_j−v_h|≥|√j−√h| tends to infinity, so a nearest unvisited point is attained after any finite number of moves. The nearest candidate is unique. ∎

The comparison uses the angle exactly and involves no floating-point distances. Huang's earlier work treats the growth bound, monotonicity and Fibonacci steps and explicitly allows a tie-breaking rule. This note concerns von Brömssen's separate question about the existence of a tie. Searches by identifier and by equivalent isosceles-triangle and distance formulations found no earlier proof of this assertion in the sources examined. [Huang's proof](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/oeis-A396911/PROOF.md)

Lean 4.35 checks the algebraic step in SpiralPolynomial.lean as GoldenAngle.cleared_distance_ne_zero. The theorem accepts a transcendental argument and algebraic-coefficient field and verifies that the cleared polynomial cannot vanish. The application of Gelfond–Schneider and the squared-distance identity are supplied in the written proof.
