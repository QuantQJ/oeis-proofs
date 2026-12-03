# Comments on OEIS entries

Each item is a comment written for the named field of an OEIS entry: a proof of a conjecture stated in the entry,
a counterexample, a corrected statement, or a pointer to where the statement is already proved. 85 items.
Numerical checks are in `checks/`; four items are also checked in Lean (`lean/`).

### A354672 (comments)
The conjecture of Jennifer Buckley is true. Proof: Let x >= 2 and D = A007913(x^2-1). The positive solutions of X^2 - D*Y^2 = 1 are X_j = T_j(X_1), j >= 1, where X_1 is the least one and T_j is the Chebyshev polynomial of the first kind. So if x is not the least solution then x = T_j(X_1) with j >= 2 and X_1 >= 2. Conversely, if x = T_m(k) with m, k >= 2 then x^2 - 1 = (k^2 - 1)*U_{m-1}(k)^2, so x^2 - 1 and k^2 - 1 have the same squarefree part D, and k < x is a smaller solution.

### A069187 (comments)
The conjecture of Ralf Stephan is true, apart from the term 1: the terms are 1 and the numbers n^2*(n^2+1) with n >= 1 and n^2+1 squarefree. Proof: Let c = ceiling(sqrt(k)) = core(k) and k = c*s^2. From (c-1)^2 < k <= c^2 we get s^2 <= c and s^2 > c - 2 + 1/c. If c = 1 then k = 1. If c >= 2 then s^2 >= c - 1, and s^2 = c is impossible because c is squarefree, so c = s^2 + 1 and k = s^2*(s^2+1). Conversely, if s^2+1 is squarefree then core(s^2*(s^2+1)) = s^2+1 and s^4 < s^2*(s^2+1) <= (s^2+1)^2.

### A399491 (formula)
Write n^2 + 1 = d*f^2 with d squarefree, and let eta = u + v*sqrt(d) be the least positive solution of u^2 - d*v^2 = -1. Then n + f*sqrt(d) = eta^j for an odd j >= 1, and a(n) is the rational part of eta^(j+2). In particular a(n) = 4*n^3 + 3*n if j = 1 and a(n) < 4*n^3 + 3*n if j >= 3. Proof: (n^2+1)*(m^2+1) is a square iff m^2 - d*t^2 = -1 for some t, and the positive solutions m + t*sqrt(d) of that equation are the odd powers of eta.

### A399491 (comments)
The conjecture of Chai Wah Wu is true: with the notation of the Formula section, the solutions of x^2 - (n^2+1)*(y^2+1) = 0 are x + y*sqrt(n^2+1) = +-sqrt(n^2+1)*eta^i with i odd, n + sqrt(n^2+1) is the fundamental unit of Z[sqrt(n^2+1)] (a unit x + sqrt(n^2+1) needs x^2 = n^2 or n^2+2, and n^2+2 is not a square), so the units of norm 1 are +-eta^(2*j*e) and there are exactly j classes of solutions, and a(n) < 4*n^3 + 3*n iff j > 1.

### A004123 (comments)
Both conjectures of Peter Bala (Jul 08 2022) are true, with phi(k) replaced by the Carmichael function A002322(k). The argument is the one B. Schreyer uses for the Fubini numbers A000670 (arXiv:2409.03799, Corollary 10): if the e.g.f. is G(exp(x)-1) with G(x) = Sum_{i>=0} g(i)*x^i, g(i) integers, then a(n) = Sum_{i} g(i)*i!*Stirling2(n,i) and i!*Stirling2(n,i) = Sum_{j=0..i} (-1)^(i-j)*binomial(i,j)*j^n. Modulo k the terms with i >= k vanish, so a(n) == Sum_{i<k} g(i)*Sum_{j<=i} (-1)^(i-j)*binomial(i,j)*j^n (mod k). For every integer j, j^(n+A002322(k)) == j^n (mod k) as soon as n >= A051903(k). Hence a(n + A002322(k)) == a(n) (mod k) for n >= A051903(k).

### A301921 (comments)
The conjecture is true; see my comment in A004123.

### A002105 (comments)
The conjecture of Peter Bala (May 08 2023) is true. Proof: from tanh(x/2) = v/(2+v), v = exp(x)-1, one gets a(n) = (-1)^(n-1)*Sum_{i=1..2n-1} (-1)^(i-1)*2^(n-i)*i!*Stirling2(2n-1,i). The 2-adic valuation of 2^(n-i)*i! is n - A000120(i) >= n - 1 - log_2(n) (as A000120(i) <= log_2(i+1) <= log_2(2n)), so for each e, 2^e divides a(n) for all large n. For odd m, modulo m only the terms with i < m remain and each is a constant times j*(-2*j^2)^(n-1), 0 <= j <= i, which is periodic in n with period dividing A002322(m) for n-1 >= A051903(m). So modulo k = 2^e*m the sequence is eventually periodic with period dividing A002322(m), which divides phi(k).

### A298210 (comments)
The three conjectures of A.H.M. Smeets (Jan 23 2018) are true, for all primes p in the residue classes 3, 5, 7 (mod 8) and 1 (mod 8) respectively. Proof: for an odd prime p let eta = 1 + sqrt(2) in F_p[sqrt(2)] and o = ord(eta). Since p | A000129(i) iff eta^(2*i) = (-1)^i, a(p) = ord(eta^4) = o/gcd(o,4). If p == 3, 5 (mod 8) then eta^(p+1) = -1, so o = 2*(p+1)/d with d odd and 4 | o, a(p) = (p+1)/(2*d) and (p+1)/a(p) = 2*d. If p == 7 (mod 8) then o | p-1 = 2*odd, so a(p) is odd and divides (p-1)/2; if (p-1)/2 is prime this forces a(p) = (p-1)/2. If p == 1 (mod 8) then o | p-1 and 8 | p-1, so 4 | (p-1)/a(p).

### A298211 (formula)
The conjecture a(k*A005385(n)) = a(k)*A005384(n) is false: A001353(5) = 209 = 11*19, so a(19) = a(11) = a(209) = 5, while the conjecture predicts a(209) = 25. What is true: for a safe prime q = 2*p+1 >= 11, a(q) = p, and for gcd(k,q) = 1, a(k*q) = lcm(a(k), p), which equals a(k)*p iff p does not divide a(k).

### A067873 (comments)
The conjecture about even terms is false: e = 170 is a term and e^2 - 1 = 3^2*13^2*19 has bigomega - omega = 2. An even number e is a term iff E = e^2 - 1 is divisible by p^4 or by p^2*q^2 for primes p <> q, so bigomega(E) - omega(E) >= 2, with equality iff E is p^2*q^2 times a squarefree number coprime to p*q (e = 170, 224, 226, 362, 424, ...).

### A055040 (formula)
The conjectured g.f. is not correct: it expands to 2, 5, 8, 11, ... (the terms divided by 3), and even after multiplying by 3 it gives 492 instead of a(61) = 486.

### A116486 (comments)
There are exactly 22 terms with largest prime factor <= 97, the largest being 1611308699 (from the complete list of pairs of consecutive 97-smooth numbers of Luca and Najman, see A002071). If a(n) < 10^n/n for the sequence A002072 and all n >= 26 (the conjecture of M. F. Hasler in A002072), then the sequence is finite with exactly these 22 terms: a term k whose largest prime factor is prime(n) satisfies k >= 2^(prime(n)-1) > 10^n/n for n >= 26.

### A141399 (comments)
The conjecture of Ken Clements follows from the conjecture of M. F. Hasler in A002072 (A002072(n) < 10^n/n): A118478(r) > 10^r/r holds for every r >= 26. Proof: m = A118478(r) satisfies m*(m+1) = t*A002110(r); for 26 <= r <= 62 no t <= M*(M+1)/A002110(r), M = floor(10^r/r), makes 4*t*A002110(r) + 1 a square (computer check of 3.3*10^11 values of t), and for r >= 63, A002110(r) > M*(M+1). The inequality A118478(r) > A002072(r) for 14 <= r <= 25 follows from the complete list of pairs of consecutive 97-smooth numbers (Luca and Najman).

### A269454 (comments)
The conjecture is true. Proof: a safe prime p = 2*p'+1 that is not == 7 (mod 8) is 5 or is == 3 (mod 8), so 2 is a quadratic nonresidue mod p and ord_p(2) divides 2*p' but not p'; hence ord_p(2) = p-1 (order 2 would give p | 3). For distinct such p, q the order of 2 mod p*q is lcm(p-1, q-1) = lcm(2*p', 2*q') = 2*p'*q' = phi(p*q)/2.

### A343260 (formula)
a(n) == 2*cos(n*Pi/3) (mod n^2) for n >= 1; in particular a(n) == 1 (mod n^2) if gcd(n,6) = 1, which proves the conjecture of Peter Bala. Proof: let V_n(P) = x^n + x^(-n) where x + 1/x = P, a polynomial in P with integer coefficients, so a(n) = V_n(n+1). Since d/dP V_n(P) = n*U_n(P) with U_n(P) = (x^n - x^(-n))/(x - 1/x), Taylor expansion at P = 1 gives V_n(1+n) == V_n(1) + n^2*U_n(1) == V_n(1) (mod n^2), and V_n(1) = 2*cos(n*Pi/3).

### A008366 (comments)
The conjecture of Gary Detlefs is true, by the argument Peter Bala gave for A008364 and A007310: for even m >= 2, Sum_{k=1..n} k^m == -Sum_{p prime, p | n, (p-1) | m} n/p (mod n) (Carlitz-von Staudt theorem), and the right side is 0 mod n iff no prime p dividing n has (p-1) | m (the term n/p has smaller p-adic valuation than all the others). For m = 10 these primes are 2, 3, 11 and for m = 12 they are 2, 3, 5, 7, 13.

### A380787 (comments)
The conjecture is true. Notation: sqrt(k) = [a_0; a_1, ..., a_L] with even period L, h = L/2, complete quotients (P_i + sqrt(k))/Q_i. By the symmetry of the period, a_h*Q_h = 2*P_h, and Q_h > 1. (a) If k is a term then a_0 - 1 <= a_h <= 2*a_0/Q_h forces Q_h = 2 for a_0 >= 4 (the terms k < 16 are 3, 7, 11), so x^2 - k*y^2 = +-2 has a solution with x, y odd, and k == 3 (mod 4). (b) If k is a prime == 3 (mod 4) then L is even, Q_h divides 4*k and 1 < Q_h < 2*sqrt(k), so Q_h = 2 (Q_h = 4 would make k even), a_h = P_h = floor((a_0 + P_h)/2), and a_h is a_0 or a_0 - 1; this part is Corollary 3.4 of D. Chakraborty and A. Saikia, On a conjecture of Mordell, arXiv:1810.05980.

### A264745 (formula)
The conjectured g.f. for row n is correct after replacing A001566(n) by A001566(n-1) = Lucas(2^n) (as printed, row 1 would have denominator 1 - 7*x + x^2 instead of 1 - 3*x + x^2). Proof: with d = 2^n, F(m+d) = L(d)*F(m) - F(m-d) since d is even, so row n satisfies u(k) = A001566(n-1)*u(k-1) - u(k-2) with u(1) = F(2^(n-1)+1) and u(0) = F(1-2^(n-1)) = F(2^(n-1)-1).

### A395754 (comments)
The conjecture is true: one of k, k+1 is even, so rad(k) | m and rad(k+1) | m imply that m is even.

### A335012 (comments)
The conjecture is true (note that A006883 includes 2, and a(2) = 1). Proof: let R(k) = (10^k-1)/9. If gcd(n,10) = 1 then R(i) == R(j) (mod n) iff 9*n | 10^|i-j| - 1, so a(n) = min(n, T) with T the multiplicative order of 10 mod 9*n; if 3 does not divide n then T = A084680(n) <= n-1 (as noted by Robert Israel) with equality iff n is a prime with primitive root 10, and if 3 | n then 3 | T, so T <> n-1. If n = s*m with s = 2^i*5^j > 1, gcd(m,10) = 1 and c = max(i,j), then R(k) mod s is constant for k >= c, so a(n) <= m + c - 1 < n - 1 unless n = 2.

### A136097 (comments)
The conjecture follows from known formulas (for q = 2 see the formulas of Werner Schulte in A135950 and of Michael Somos here): the matrix inverse of the triangle of Gaussian binomial coefficients [n,k]_q has entries (-1)^(n-k)*q^binomial(n-k,2)*[n,k]_q, so its n-th central term is (-1)^n*q^(n*(n-1)/2)*[2n,n]_q, and [2n,n]_q/[n+1]_q = [2n,n]_q - q*[2n,n+1]_q is the q-Catalan polynomial.

### A131418 (comments)
The conjecture is true: digsum(x) == x (mod 9), so digsum(n) = digsum(n + digsum(n)) implies n == 2*n (mod 9).

### A120737 (comments)
The conjecture of Ctibor O. Zizka is true: if d(k) = Product (e_i + 1) divides the squarefree number rad(k), then the omega(k) factors e_i + 1 >= 2 are pairwise coprime, so the squarefree number d(k) has at least omega(k) distinct prime factors, all of them among the omega(k) primes dividing k; hence d(k) = rad(k).

### A047618 (formula)
The conjecture a(n) + a(n+1) + a(n+2) = 8*n - 1 (and its equivalent recurrence form) is true, by the formula of Wesley Ivan Hurt above: a(3*j+1) = 8*j, a(3*j+2) = 8*j+2, a(3*j+3) = 8*j+5.

### A173614 (formula)
The conjecture a(n) = A002322(A007947(n)) is true: the Carmichael function of a squarefree number is the lcm of p-1 over its prime factors p.

### A163617 (formula)
The conjecture a(n) = A003188(n) + (6*n + 1 - (-1)^n)/4 is true for n >= 0 (and, with two's complement XOR, for n < 0 starting from a(-1) = -1), by induction using A003188(2*n) = 2*A003188(n) + (n mod 2) and A003188(2*n+1) = 2*A003188(n) + 1 - (n mod 2).

### A090079 (formula)
The conjectured formula is true: a(n) is the alternating binary word 1010... of length A005811(n) whose last bit is that of n, which is (2^(A005811(n)+1) - 2)/3 if n is even and (2^(A005811(n)+1) - 1)/3 if n is odd (n >= 1; for n = 0 use A005811(0) = 0).

### A063956 (formula)
The conjecture a(n*m) = a(n) + a(m) - a(gcd(n^2, m)) - a(gcd(n, m^2)) is true: for a prime p with exponents e in n and f in m, p is counted [e+f = 1] times on the left and [e = 1] + [f = 1] - [min(2*e, f) = 1] - [min(e, 2*f) = 1] times on the right, and these agree in all cases.

### A088883 (comments)
The conjecture is true: the concatenation c of p and its reversal has digit sum twice that of p, so c + 2 == 2*p + 2 (mod 3), which is divisible by 3 (and larger than 3) if p == 2 (mod 3). Similarly c - 2 is divisible by 3 if p == 1 (mod 3), so c + 2 and c - 2 are never both prime for p > 3.

### A088884 (comments)
The conjecture is true: the concatenation c of p and its reversal satisfies c - 2 == 2*p - 2 (mod 3), which is divisible by 3 (and larger than 3) if p == 1 (mod 3).

### A106249 (comments)
The conjecture is true in the form: a(n-1) is the number of roots of x^n + 1 with negative real part, n >= 1. That number is the number of odd integers in the open interval (n/2, 3*n/2), which increases by 2 when n increases by 4, and the first five values are 1, 0, 1, 2, 3 = a(0..4). (The formula of Oct 31 2012 needs the same shift.)

### A047239 (comments)
The conjecture of Clark Kimberling is true: a sum of three terms is == 0, 3, 4 or 5 (mod 6), and every m >= 3 in these classes is such a sum with smaller terms: m = (m-2)+1+1, (m-3)+1+2, (m-4)+2+2, (m-4)+2+2 for m == 3, 4, 5, 0 (mod 6), where the first summand is a term smaller than m (given a(1) = 1).

### A001481 (comments)
The conjecture of J. Lowell is true for positive terms (the sums with a zero term are 0 + 2^k, k >= 0, including 0 + 1): if x < y are positive terms with x + y = 2^k and x is odd, then x == 1 (mod 4) and y == 3 (mod 4), which is not a term; if x and y are even then x/2 and y/2 are terms with sum 2^(k-1), and one repeats.

### A154138 (formula)
The conjectures are true. With X = 2*k+1, 3 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -23, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154140 (formula)
The conjectures are true. With X = 2*k+1, 6 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -47, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154141 (formula)
The conjectures are true. With X = 2*k+1, 8 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -63, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154143 (formula)
The conjectures are true. With X = 2*k+1, 10 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -79, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154148 (formula)
The conjectures are true. With X = 2*k+1, 21 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -167, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154150 (formula)
The conjectures are true. With X = 2*k+1, 24 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -191, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154151 (formula)
The conjectures are true. With X = 2*k+1, 25 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -199, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154153 (formula)
The conjectures are true. With X = 2*k+1, 28 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -223, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146. The closed form in the linked image of David A. Corneth is off by a constant as drawn (it gives a(n) - 7); it is correct if the term "- 1" inside the first bracket is replaced by "- 1/15", i.e. a(n) = (15/2)*(((-1+sqrt(2))/2)*(3+sqrt(8))^j + ((-1-sqrt(2))/2)*(3-sqrt(8))^j) - 1/2 + (-1)^n*(((2-sqrt(2))/4)*(3+sqrt(8))^j + ((2+sqrt(2))/4)*(3-sqrt(8))^j) with j = floor((n+1)/2): both sides satisfy b(n) = 6*b(n-2) - b(n-4) + 2 and agree for n = 1..4.

### A154154 (formula)
The conjectures are true. With X = 2*k+1, 30 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -239, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146.

### A154144 (formula)
The conjectures are true. With X = 2*k+1, 13 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -103, whose solutions with m > 0 form 2 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-2) - a(n-4) + 2 for n > 4, and the g.f. follows from the first 5 terms. This is the argument of Robert Israel's proof in A154146. (In the formula of Nov 10 2009, "n>2" should be "n>4".)

### A154145 (formula)
The conjectures are true. With X = 2*k+1, 15 + k*(k+1)/2 = m^2 is X^2 - 8*m^2 = -119, whose solutions with m > 0 form 4 classes under multiplication by 3 + sqrt(8); listing them in increasing order gives a(n) = 6*a(n-4) - a(n-8) + 2 for n > 8, and the g.f. follows from the first 9 terms. This is the argument of Robert Israel's proof in A154146. The lines of Nov 13 2009 are incorrect: a(5) = 20, not 6*a(3) - a(1) + 2 = 37; the correct statement is a(n) = 6*a(n-4) - a(n-8) + 2 for n > 8.

### A129756 (comments)
Let c(n) be the number of roots with positive real part of x^n - x^(n-1) - ... - x - 1. The conjecture of Michel Lagneau is false as stated (n = 4: c(4) = 1, a(4) = 3) but true with a shift of index: c(n) = a(n-1) for n >= 1. Proof: (x-1)*P(x) = x^(n+1) - 2*x^n + 1 =: Q_1(x), where Q_s(x) = x^(n+1) - 2*x^n + s. For s > 0, Q_s has no zero on the imaginary axis (for x = i*y, y > 0, (i*y)^n*(2 - i*y) = s would need n*Pi/2 - arctan(y/2) == 0 (mod 2*Pi)), so the number of zeros with positive real part does not depend on s. As s -> 0+ one zero tends to 2 and the others are x ~ (s/2)^(1/n)*w with w^n = 1; those with w = +-i (when 4 | n) have negative real part, since arg(2 - x) < 0 near +i. So Q_1 has 1 + #{w^n = 1, Re(w) > 0} zeros with positive real part, and removing x = 1 leaves 2*ceiling(n/4) - 1 = 2*floor((n-1)/4) + 1 for P. No zero is on the imaginary axis.

### A083219 (comments)
Let c(n) be the number of roots with negative real part of x^n - x^(n-1) - ... - x - 1. The conjecture of Michel Lagneau is false as stated (n = 4: c(4) = 3, a(4) = 2) but true with a shift of index: c(n) = a(n-1) for n >= 1, that is, c(n) = n - 1 - 2*floor((n-1)/4) (n minus the count for the right half-plane, see A129756). The formula a(n) = n - A129756(n) of the same date should read a(n) = n + 1 - A129756(n). Proof: (x-1)*P(x) = x^(n+1) - 2*x^n + 1 =: Q_1(x), where Q_s(x) = x^(n+1) - 2*x^n + s. For s > 0, Q_s has no zero on the imaginary axis (for x = i*y, y > 0, (i*y)^n*(2 - i*y) = s would need n*Pi/2 - arctan(y/2) == 0 (mod 2*Pi)), so the number of zeros with positive real part does not depend on s. As s -> 0+ one zero tends to 2 and the others are x ~ (s/2)^(1/n)*w with w^n = 1; those with w = +-i (when 4 | n) have negative real part, since arg(2 - x) < 0 near +i. So Q_1 has 1 + #{w^n = 1, Re(w) > 0} zeros with positive real part, and removing x = 1 leaves 2*ceiling(n/4) - 1 = 2*floor((n-1)/4) + 1 for P. No zero is on the imaginary axis.

### A023408 (comments)
The conjecture is true. If a power of 2 ends in k digits 5 or 6, these k digits form a number divisible by 2^k, which is A053336(k) (the only k-digit number with digits 5, 6 divisible by 2^k). 10^k - A053336(k) is divisible by 2^k and its digits are 9 - d for each digit d of A053336(k), except the last digit, which is 10 - 6 = 4; so it equals A035014(k), and a(n) + A023402(n) = 9 for n > 1 (and 10 for n = 1).

### A053336 (formula)
The conjecture a(n) = 10^n - A035014(n) is true: 10^n - a(n) is divisible by 2^n and its digits are 9 - d for each digit d of a(n), except the last digit, which is 10 - 6 = 4; so it is the unique n-digit number with digits 3, 4 divisible by 2^n.

### A225004 (comments)
The conjecture is true. Let a(n) = n*k. If p^f || k and p^e || n with f > e >= 0, then d(n*k)/d(n) >= (e+f+1)/(e+1) >= 2. Hence f <= e for every prime p, that is, k divides n.

### A340896 (comments)
The conjecture is true: d(n^2)/d(n) is the product of (2*e+1)/(e+1) over the exponents e of n, which is < 2 if n has at most one prime factor and >= (3/2)^2 > 2 otherwise. More generally n*k is in row n if and only if d(n*k) < 2*d(n), which forces k | n (see A225004).

### A059906 (formula)
Both conjectured formulas are true for n >= 0. Let b_i be the binary digits of n, so a(n) = Sum_{j>=0} b_(2j+1)*2^j and floor(n/2^k) = Sum_{i>=k} b_i*2^(i-k). In -Sum_{k>=1} (-1)^k*2^floor(k/2)*floor(n/2^k) the coefficient of b_i is Sum_{k=1..i} (-1)^(k+1)*2^(floor(k/2)+i-k); the terms k = 2j-1 and k = 2j cancel, leaving 0 for i even and 2^((i-1)/2) for i odd. The first formula equals the second because (sqrt(2)^v + (-sqrt(2))^v)/2 is 2^(v/2) for v even and 0 for v odd, and the number of k <= n with A007814(k) = v is floor(n/2^v) - floor(n/2^(v+1)).

### A090996 (formula)
The conjecture is true for n > 0. Let L = w(n+1). If n+1 is not a power of 2 then w(n) = L and 2^(L+1) - n - 1 is the complement of n on L+1 bits, whose highest 1 bit is at position L - a(n); the formula gives L - (L - a(n)). If n+1 = 2^L then w(n) = L-1 and the formula gives 2*L - L = L = a(n).

### A191107 (comments)
The conjectures above are true. Writing x = 3*z + 1, the rules x -> 3*x-2, 3*x+1 become z -> 3*z, 3*z+1 starting from z = 0, so a(n) = 3*A005836(n) + 1 (which also proves the comment of Peter Munn). Then a(n) = 3*A003278(n) - 2 since A003278(n) = A005836(n) + 1; a(n) = (A055246(n)+1)/2 since A055246(n) = 6*A005836(n) + 1; a(n) = A190640(n)/2 since A190640(n) = 6*A005836(n) + 2; and a(n) = A003278(2*n-1) since A005836(2*n-1) = 3*A005836(n).

### A003278 (formula)
The conjecture is true: a(n) = A005836(n) + 1, A055246(n) = 6*A005836(n) + 1, and A191107(n) = 3*A005836(n) + 1 (see A191107).

### A055246 (comments)
The conjectures of L. Edson Jeffery are true. Rule: writing x = 6*z + 1, x -> 3*x-2, 3*x+4 becomes z -> 3*z, 3*z+1 starting from z = 0, which generates A005836, and a(n) = 6*A005836(n) + 1. a(n) = 2*A191107(n) - 1 = 6*A003278(n) - 5: see A191107. Last identity: (2*n-1)*2^(k-1) - 1 is n-1 in binary followed by a 0 and k-1 ones, so A005836((2*n-1)*2^(k-1)) = 3^k*A005836(n) + (3^(k-1)-1)/2, and a((2*n-1)*2^(k-1)) + 2 = 3^k*a(n).

### A190640 (formula)
The conjecture a(n) = A055246(n) + 1 is true: both sides equal 6*A005836(n) + 2 (by a(n) = A005823(2*n) and A055246(n) = 1 + 3*A005823(n)).

### A023887 (formula)
The conjecture of Velin Yanev is true: both sides are multiplicative in n, and for n = p^e, sigma(p^(m*e+m-1))/sigma(p^(m-1)) = (p^(m*(e+1)) - 1)/(p^m - 1) = sigma_m(p^e).

### A179504 (formula)
The conjecture is true: with v = A007814(n), sigma_n(2*n)/sigma_n(n) = sigma_n(2^(v+1))/sigma_n(2^v) = (2^(n*(v+2)) - 1)/(2^(n*(v+1)) - 1) = 2^n + (2^n - 1)/(2^(n*(v+1)) - 1).

### A006364 (formula)
The conjecture is true: a(2*j-1) = 2*A001969(j) and a(2*j) = 2*A001969(j) + 1, with A001969(j) = 2*j - 2 + A010060(j-1) (see A001969). For n = 2*j-1 the formula gives 4*j - 3 - (-1)^A010060(j-1), and for n = 2*j, since A000120(2*j-1) = A000120(j-1) + 1, it gives 4*j - 2 - (-1)^A010060(j-1).

### A191450 (formula)
The conjecture is true (and is used as the definition of the transposed array A254051): the first column is the complement of {3*m-1}, which is A032766(n), and A(n,k+1) = 3*A(n,k) - 1 gives A(n,k) - 1/2 = 3^(k-1)*(A(n,1) - 1/2).

### A095121 (comments)
The conjecture is true: for n >= 1 it is the statement proved by Peter Schorn in A000918 (a(n) = A000918(n+1) and A007814(A000108(m)) = A000120(m+1) - 1), and for n = 0 the least m > 0 with m+1 a power of 2 is 1 = a(0).

### A327123 (formula)
The conjecture is true: x^k/(1 + x^(2*k)) = Sum_{j>=0} (-1)^j*x^(k*(2*j+1)) gives a(n) = Sum_{d|n} sin(d*Pi/2)*phi(n/d), and exactly phi(n/d) of the k in 1..n have gcd(k,n) = d.

### A352082 (formula)
The conjecture is true for n > 0. a(n) = 2^n*Sum_{k=0..floor(n/2)} (n/2 - k)^n, and zeta(-n, a) - zeta(-n, a+N) = Sum_{i=0..N-1} (a+i)^n. For even n this gives 2^n*(zeta(-n) - zeta(-n, n/2+1)) with zeta(-n) = 0; for odd n it gives 2^n*(zeta(-n, 1/2) - zeta(-n, n/2+1)) with zeta(s, 1/2) = (2^s - 1)*zeta(s).

### A094420 (formula)
The conjecture is true: it is the formula Bo(r, n) = (1/(r+1))*Sum_{k>=1} k^n*(r/(r+1))^k of A094416 with r = n.

### A088500 (formula)
The conjecture is true for n >= 0: Pochhammer(2*x, n) = Sum_{k=0..n} |Stirling1(n,k)|*2^k*x^k and Integral_{x=0..oo} x^k*exp(-x) dx = k! give the formula above.

### A227917 (formula)
The conjecture is true for n >= 1: Pochhammer(x, n) = Sum_{k=1..n} |Stirling1(n,k)|*x^k and Integral_{x=0..oo} x^k*exp(-2*x) dx = k!/2^(k+1) give the formula of Ilya Gutkovskiy above.

### A211516 (formula)
The conjecture is true. For fixed w the number of (x,y) with x + y = w^2 is w^2 - 1 if w^2 <= n+1 and 2*n + 1 - w^2 if n+1 <= w^2 <= 2*n (and w <= n holds automatically, since floor(sqrt(2*n)) <= n). With s = w(n), t = w(2*n) and S(m) = m^3/3 + m^2/2 + m/6, a(n) = S(s) - s + (2*n+1)*(t-s) - (S(t) - S(s)), which expands to the formula.

### A000531 (formula)
The conjecture of L. Edson Jeffery is true when read with exponent 2*n: a(n) = 2^(2*n)*Sum_{k=1..n} cos(k*Pi/(2*n+1))^(2*n). (As printed, "^2*n", it holds only for n = 1.) Proof: with N = 2*n+1, cos(t)^(2*n) = 4^(-n)*Sum_{j} binomial(2*n,j)*exp(i*(2*n-2*j)*t), and Sum_{k=0..N-1} exp(2*Pi*i*(n-j)*k/N) is N for j = n and 0 otherwise; so Sum_{k=0..N-1} cos(k*Pi/N)^(2*n) = N*binomial(2*n,n)/4^n. The term k = 0 is 1 and the terms k and N-k are equal, which gives ((2*n+1)*binomial(2*n,n) - 4^n)/2, the formula of Simon Norton above.

### A203774 (formula)
The conjecture is true. From the definition, v(2n)/v(2n-1) = Product_{j=1..2n-1} (floor(j/2)^2 + n^2) = n^2*Product_{m=1..n-1} (m^2+n^2)^2, so a(n) = n*Product_{m=1..n-1} (n^2+m^2). On the other hand Gamma(n+i*n)*Gamma(n-i*n) = |Gamma(i*n)|^2*Product_{k=0..n-1} (k^2+n^2) and |Gamma(i*n)|^2 = Pi/(n*sinh(Pi*n)).

### A203775 (formula)
The conjecture is true: v(2n+1)/(2*v(2n)) = n^2*Product_{m=1..n-1} (m^2+n^2)^2 * n^2, so a(n) = n^2*Product_{m=1..n-1} (n^2+m^2) = n*A203774(n); see A203774.

### A075362 (comments)
The conjecture that the antidiagonal sums are A023855 is true by definition: on the antidiagonal n + k = m + 1 the entries are (m+1-k)*k for 1 <= k <= floor((m+1)/2).

### A040027 (formula)
The conjecture of Velin Yanev is true. Let c(k) = A058006(k), y = exp(x) - 1, F = Sum_{k>=0} c(k)*y^k/k!. Since Sum_{n>=0} Stirling2(n+1,k+1)*x^n/n! = exp(x)*y^k/k!, the right side has e.g.f. G = (1+y)*F. From c(k+1) = c(k) + (-1)^(k+1)*(k+1)! we get dF/dy = F - 1/(1+y)^2. Put A = F - 1/(1+y); then A(0) = 0 and dA/dx = (1+y)*F = G, so G = 1 + exp(x)*Integral_{0..x} G, that is, g(0) = 1 and g(n) = Sum_{j=1..n} binomial(n,j)*g(j-1), the recurrence of this sequence.

### A000807 (formula)
The conjecture is true: exp(z*cosh(u)) = BesselI(0,z) + 2*Sum_{k>=1} BesselI(k,z)*cosh(k*u); take z = 2, multiply by exp(-2) and compare the coefficients of u^(2*n)/(2*n)! for n > 0 (termwise differentiation is justified by |BesselI(k,z)| <= (|z|/2)^k*exp(|z|^2/4)/k!).

### A260884 (formula)
The conjecture is true: exp(z*cosh(u)) = BesselI(0,z) + 2*Sum_{k>=1} BesselI(k,z)*cosh(k*u); take z = -1, multiply by e and compare the coefficients of u^(2*n)/(2*n)! for n > 0.

### A003722 (formula)
The conjecture is true for n >= 0: putting t = i*exp(u) in exp(z*(t+1/t)/2) = Sum_{k} BesselI(k,z)*t^k and taking imaginary parts gives sin(z*sinh(u)) = 2*Sum_{k>=1} (-1)^(k-1)*BesselI(2*k-1,z)*sinh((2*k-1)*u); take z = 1 and compare the coefficients of u^(2*n+1)/(2*n+1)!.

### A059099 (formula)
The conjecture is true for n > 0 (and for n = 0 with 0^0 = 1). Gamma(k+1,2)/k! = exp(-2)*Sum_{j=0..k} 2^j/j!, so Sum_{k>=0} exp(k*x)*Gamma(k+1,2)/(2^(k+1)*k!) = exp(-2)*Sum_{j>=0} (2^j/j!)*Sum_{k>=j} exp(k*x)/2^(k+1) = exp(-2)*exp(exp(x))/(2 - exp(x)), analytic for Re(x) < log(2); multiply by e and compare coefficients.

### A222058 (formula)
The conjecture is true (with 0^0 = 1 for n = 0): Sum_{k>=0} H(k)*z^k = -log(1-z)/(1-z) at z = exp(x)/2 gives Sum_{k>=0} exp(k*x)*(H(k) - log(2))/2^(k+1) = -log(2 - exp(x))/(2 - exp(x)). Equivalently, it is eq. (34) of the Dil-Kurt paper at x = 1/2.

### A352117 (formula)
The conjecture is true: Sum_{k>=0} binomial(2*k,k)*w^k = 1/sqrt(1-4*w) at w = exp(2*x)/8 gives 1/sqrt(2 - exp(2*x)) = 2^(-1/2)*Sum_{k>=0} binomial(2*k,k)*8^(-k)*exp(2*k*x) for Re(x) < log(2)/2; compare the coefficients of x^n/n!.

### A190314 (formula)
The first conjecture is true: ((t+1)^n - 1)/t = Sum_{k=1..n} binomial(n,k)*t^(k-1) and Integral_{t=0..oo} t^(k-1)*exp(-n*t) dt = (k-1)!/n^k give a(n) = Sum_{k=1..n} (k-1)!*binomial(n,k)*n^(n-k), the formula of Geoffrey Critzer above.

### A264596 (formula)
The conjecture of Velin Yanev is true. First, the recurrence a(2n) = a(n), a(2n+1) = a(n) + n + 1 follows from the definition: a(n) counts the m < n whose reversed binary string is lexicographically smaller; for n = 2m these are 0 and the 2j with j below m in the order, and for n = 2m+1 they are the m+1 even numbers and the 2j+1 with j below m in the order. Second, let W(n) = A007814(A293290(n)). Since v_2(j^2+k^2) is 1 for j, k odd, 0 for j+k odd, and 2 + v_2((j/2)^2+(k/2)^2) for j, k even, W(n) = O*(O+1)/2 + E*(E+1) + W(E) with O = ceiling(n/2), E = floor(n/2). Hence b(n) = n*(n+3)/2 - W(n) satisfies b(2m) = b(m), b(2m+1) = b(m) + m + 1, b(0) = 0.

### A030101 (formula)
The conjecture of Velin Yanev is true, by induction using w(2n) = w(n), w(2n+1) = w(n) + n + 1 (see A264596). Write n = 2^L + r, r = A053645(n). For n = 1: w(1) - w(0) = 1. For n = 2m > 1: r = 2r', w(n) - w(r) = w(m) - w(r') and a(2m) = a(m). For n = 2m+1 > 1: r = 2r'+1, w(n) - w(r) = w(m) - w(r') + 2^(L-1) and a(2m+1) = a(m) + 2^L.

### A126198 (formula)
The conjecture is true by definition: the "postage stamp" array F(n,m) of A007059 is the number of compositions of n into parts <= m, that is T(n,m), and A039671(n) = Sum_{m=0..n} F(n,m) with F(n,0) = 0 for n > 0.

### A039671 (formula)
The conjecture is true by definition: F(n,m) of A007059 is the number of compositions of n into parts <= m, which is A126198(n,m) for 1 <= m <= n, and F(n,0) = 0 for n > 0.

### A165556 (comments)
The block pattern in the old name, equivalently the conjectured formula of Velin Yanev, is true: it is Theorem 3.2 of Naito, Yamauchi, Minematsu and Miyadera, The Josephus Problem in Both Directions, Visual Mathematics 12(3), 2010 (stated there with floor(log_2(n)); the two forms differ only when n+1 is a power of 2, where n is odd and both give an odd JI(n)). The proofs there are sketched from figures. A self-contained proof from the eight recurrences above: let M(n) = ceiling(log_2(n+1)) - 1. Claim: 1 <= JI(n) <= n, and if M(n) is odd then JI(n) is odd, JI(2q) <= q, JI(2q+1) >= q+2, while if M(n) is even then JI(n) == n (mod 2), JI(2q) >= q+2, JI(2q+1) <= q+1. This holds for n = 1..7 (JI = 1, 1, 3, 4, 3, 6, 1). For n = 8q+r >= 8 one has M(n) = M(2q) + 2 for r < 4 and M(n) = M(2q+1) + 2 for r >= 4. If M is odd then the floor terms are 0, 0, 1, 1 and JI(8q+r) = 4a-1, 8q+5-4a, 4a-3, 8q+7-4a, 8q+9-4b, 4b-1, 8q+11-4b, 4b-3 with a = JI(2q) <= q, b = JI(2q+1) >= q+2; if M is even they are 1, 1, 0, 0 and JI(8q+r) = 4a-2, 8q+5-4a, 4a-4, 8q+7-4a, 8q+8-4b, 4b-1, 8q+10-4b, 4b-3 with a >= q+2, b <= q+1. In each case the parity and the bounds for n = 8q+r follow. The eight recurrences themselves follow by tracking the play until 2q or 2q+1 persons are left: the persons left then form, after relabeling (and a reflection for r = 1, 3, 4, 6), the starting position of the game with 2q or 2q+1 persons.
   LINK to add in A165556 and A325594: M. Naito, T. Yamauchi, D. Minematsu and R. Miyadera, <a href="http://www.mi.sanu.ac.rs/vismath/josehus2010/index.html">The Josephus Problem in Both Directions</a>, Visual Mathematics 12(3), 2010.
   (Full proof of the recurrences: josephus/PROOF.md.)

### A190314 (formula)
The second conjecture of Velin Yanev is true, with Gamma(1-n, -n) on the branch cut taken as the limit from above (Gamma(0, -x) = -Ei(x) - i*Pi for x > 0; with the limit from below the right side would be a(n) + 2*Pi*i*n^n). Proof: Gamma(1-n, z) = ((-1)^(n-1)/(n-1)!)*(Gamma(0, z) - exp(-z)*Sum_{k=0..n-2} (-1)^k*k!/z^(k+1)), Ei(n) = gamma + log(n) + Sum_{k>=1} n^k/(k*k!), psi(n) = -gamma + H(n-1) and n*hypergeom([1,1],[2,n+2],n)/(n+1) = Sum_{k>=1} n^k/(k*(n+1)_k) turn the claim into a(n)/n^n = G(n), where G(x) = exp(x)*Sum_{k=0..n-1} k!/x^(k+1) - Sum_{k>=1} x^k/(k*k!) - H(n) + Sum_{k>=1} x^k/(k*(n+1)_k). By the formula of Geoffrey Critzer above, a(n)/n^n = F(n) with F(x) = Sum_{k=1..n} binomial(n,k)*(k-1)!/x^k. Both F'(x) and G'(x) equal 1/x - n!*x^(-n-1)*Sum_{j=0..n} x^j/j!, and the constant terms of the Laurent expansions of F and G at 0 are both 0 (for G: Sum_{k=0..n-1} k!/(k+1)! - H(n)), so F = G.
