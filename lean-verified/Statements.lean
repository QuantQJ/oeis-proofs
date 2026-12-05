/-
Statements of the results in this directory, isolated from their proofs.

This file imports only Mathlib.  For each OEIS entry it contains the definitions the statement
needs and one `def <Name> : Prop` per theorem, with a docstring giving the statement in words and
its source.  It contains no proofs of theorems.  `Verify.lean` imports this file and the proof
files in `Proofs/` and proves every `Prop` below.

Conventions.
* "Entry" means the page https://oeis.org/A<number> as read on 2026-12-05.
* Where the sequence is not defined here from the name line of the entry, the docstring of the
  definition says which line of the entry is used instead.
* A statement marked PARTIAL proves only the part of the entry's conjecture that its docstring
  describes; the docstring also says what is not proved.
* A statement that depends on a theorem not available in Mathlib carries that theorem as an
  explicit hypothesis inside the `Prop` (only `A396911`).

Lean 4.35.0, Mathlib v4.35.0 (56a005855ea1).
-/
import Mathlib

namespace Statements

/-! ## A023887 -/
namespace A023887

/-- sigma_k(n): the sum of the k-th powers of the divisors of n. -/
def sigmaPow (k n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ k

/-- A007947: rad(n), the product of the distinct primes dividing n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A023887 (offset 1), name line: a(n) = sigma_n(n), the sum of the n-th powers of the divisors
of n. -/
def a (n : ℕ) : ℕ := sigmaPow n n

/-- PROVED.  Formula line of A023887, "Conjecture: sigma_m(n) = sigma(n^m * rad(n)^(m-1)) /
sigma(rad(n)^(m-1)) for n > 0 and m > 0, where sigma = A000203 and rad = A007947" (Velin Yanev,
Aug 24 2017).  Stated over the natural numbers: the divisor divides exactly, and the quotient
equals sigma_m(n). -/
def Yanev : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    sigmaPow 1 (rad n ^ (m - 1)) ∣ sigmaPow 1 (n ^ m * rad n ^ (m - 1)) ∧
    sigmaPow m n = sigmaPow 1 (n ^ m * rad n ^ (m - 1)) / sigmaPow 1 (rad n ^ (m - 1))

/-- PROVED.  The case m = n of `Yanev`, for the sequence of the entry itself:
a(n) = sigma(n^n * rad(n)^(n-1)) / sigma(rad(n)^(n-1)) for n > 0. -/
def YanevDiagonal : Prop :=
  ∀ n : ℕ, 0 < n → a n = sigmaPow 1 (n ^ n * rad n ^ (n - 1)) / sigmaPow 1 (rad n ^ (n - 1))

end A023887

/-! ## A264745 -/
namespace A264745

open PowerSeries

/-- A264745, name line: A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), n, k >= 1 (`Nat.fib` is
Mathlib's Fibonacci sequence, F(0) = 0, F(1) = 1). -/
def A (n k : ℕ) : ℕ := Nat.fib (2 ^ (n - 1) * (2 * k - 1) + 1)

/-- A001566 (offset 0), name line: a(0) = 3; thereafter a(n) = a(n-1)^2 - 2. -/
def A001566 : ℕ → ℤ
  | 0 => 3
  | n + 1 => A001566 n ^ 2 - 2

/-- The ordinary generating function of row n: Sum_{k>=1} A(n,k) x^k. -/
noncomputable def rowGF (n : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (A n k : ℤ)

/-- PROVED.  Formula line of A264745: "Conjectured g.f. for row n: x*(A000045(2^(n-1)+1) -
A000045(2^(n-1)-1)*x)/(1 - A001566(n)*x + x^2), n >= 1."  The statement proved has A001566(n-1)
in place of A001566(n) (see `PrintedFormFails`); it is written with the denominator cleared, as
an identity of formal power series over the integers:
(Sum_{k>=1} A(n,k) x^k) * (1 - A001566(n-1)*x + x^2) = x*(F(2^(n-1)+1) - F(2^(n-1)-1)*x). -/
def RowGF : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    rowGF n * (1 - C (A001566 (n - 1)) * X + X ^ 2)
      = X * (C (Nat.fib (2 ^ (n - 1) + 1) : ℤ) - C (Nat.fib (2 ^ (n - 1) - 1) : ℤ) * X)

/-- PROVED.  The formula exactly as printed in the entry, with A001566(n), is false for n = 1. -/
def PrintedFormFails : Prop :=
  rowGF 1 * (1 - C (A001566 1) * X + X ^ 2)
    ≠ X * (C (Nat.fib (2 ^ (1 - 1) + 1) : ℤ) - C (Nat.fib (2 ^ (1 - 1) - 1) : ℤ) * X)

end A264745

/-! ## A394725 -/
namespace A394725

/-- The sum of the proper divisors of `k`, each raised to some power greater than zero, can be
made equal to `T`. -/
def Rep (k T : ℕ) : Prop :=
  ∃ e : ℕ → ℕ, (∀ d ∈ k.properDivisors, 0 < e d) ∧ ∑ d ∈ k.properDivisors, d ^ e d = T

/-- A394725, name line: "Numbers k such that the sum of its proper divisors, each to some power
greater than zero, is equal to 2*k." -/
def IsTerm (k : ℕ) : Prop := Rep k (2 * k)

/-- The variant asked about in the comment of the entry: target k^2 instead of 2*k. -/
def IsSquareTerm (k : ℕ) : Prop := Rep k (k ^ 2)

/-- PROVED.  Comment of A394725: "Is this equal to the numbers that have such an exponent
configuration for k^2 instead of 2*k?  Looks like the terms for k^2 are a subsequence."  Answer:
no in both directions.  22 is a term of A394725 and not of the k^2 variant; 80 is a term of the
k^2 variant and not of A394725. -/
def Incomparable : Prop :=
  (IsTerm 22 ∧ ¬ IsSquareTerm 22) ∧ (IsSquareTerm 80 ∧ ¬ IsTerm 80)

end A394725

/-! ## A057081 -/
namespace A057081

/-- A057081 (offset 0) by the recurrence of the entry's formula line, a(n) = 9*a(n-1) - a(n-2),
a(0) = 1, a(1) = 10.  The name line is "Even-indexed Chebyshev U-polynomials evaluated at
sqrt(11)/2"; `NameLine` states that the two descriptions agree. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | n + 2 => 9 * a (n + 1) - a n

/-- s(k) = a(0) + a(1) + ... + a(k-1), as in the entry. -/
def s (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a i

/-- PROVED.  The sequence defined by the recurrence is the sequence of the name line:
a(n) = U_{2n}(sqrt(11)/2), with Mathlib's Chebyshev polynomials of the second kind. -/
def NameLine : Prop :=
  ∀ n : ℕ, (a n : ℝ) = (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval (Real.sqrt 11 / 2)

/-- PROVED.  Formula line of A057081 (Peter Bala, Jun 08 2025): "Conjecture: for k >= 1,
Sum_{n >= 1} (-1)^(n+1)/(a(k*n) - s(k)/a(k*n)) = 1/(1 + a(k)) where s(k) = a(0) + a(1) + ... +
a(k-1)."  The infinite sum is the limit of the partial sums, in the rational numbers. -/
def Bala : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) / ((a (k * n) : ℚ) - s k / a (k * n)))
      Filter.atTop (nhds (1 / (1 + (a k : ℚ))))

/-- PROVED.  Finite form with a shift r (not in the entry; it implies `Bala` for r = 0): for all
r, k, N >= 0,
Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
  = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1))).
The summand a/(a^2 - s) is the entry's 1/(a - s/a). -/
def FiniteSum : Prop :=
  ∀ r k N : ℕ,
    ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k))
      = 1 / ((a r : ℚ) + a (r + k))
        + (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1)))

/-- PROVED.  The infinite sum with a shift r: for k >= 1 and r >= 0 the partial sums of
Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) tend to 1/(a(r) + a(r+k)). -/
def InfiniteSum : Prop :=
  ∀ r k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k)))
      Filter.atTop (nhds (1 / ((a r : ℚ) + a (r + k))))

end A057081

/-! ## A191107 and A055246 (with A003278, A190640) -/
namespace Cantor

/-- Membership in A191107, name line: "Increasing sequence generated by these rules: a(1)=1, and
if x is in a then 3x-2 and 3x+1 are in a." -/
inductive Gen191107 : ℕ → Prop
  | one : Gen191107 1
  | left {x : ℕ} : Gen191107 x → Gen191107 (3 * x - 2)
  | right {x : ℕ} : Gen191107 x → Gen191107 (3 * x + 1)

/-- A191107 (offset 1): the n-th element, in increasing order, of the generated set. -/
noncomputable def a191107 (n : ℕ) : ℕ := Nat.nth Gen191107 (n - 1)

/-- A003278 (offset 1), first definition in its name line: "a(n)-1 in ternary = n-1 in binary".
(The name line continues with a second description, by avoiding 3-term arithmetic progressions;
that one is not used here.) -/
def a003278 (n : ℕ) : ℕ := 1 + Nat.ofDigits 3 (Nat.digits 2 (n - 1))

/-- A190640 (offset 1), name line: "Numbers whose base-3 expansion ends in 2 and does not contain
any 1's", in increasing order.  "Ends in 2" is written as x mod 3 = 2. -/
noncomputable def a190640 (n : ℕ) : ℕ :=
  Nat.nth (fun x => 1 ∉ Nat.digits 3 x ∧ x % 3 = 2) (n - 1)

/-- Cantor middle-third construction on integer numerators: after `j` steps the closed intervals
that remain are `[c/3^j, (c+1)/3^j]` for `c` in `cantorKept j` (in increasing order).  One step
replaces `[c/3^j, (c+1)/3^j]` by its two outer thirds, whose left numerators over `3^(j+1)` are
`3c` and `3c+2`. -/
def cantorKept : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (cantorKept j).flatMap (fun c => [3 * c, 3 * c + 2])

/-- The open intervals erased at step `k ≥ 1` are the middle thirds `((3c+1)/3^k, (3c+2)/3^k)` of
the intervals kept after `k-1` steps; `cantorErased k` lists their left numerators in increasing
order. -/
def cantorErased (k : ℕ) : List ℕ := (cantorKept (k - 1)).map (fun c => 3 * c + 1)

/-- A055246 (offset 1).  The name line is "At step number k >= 1 the 2^(k-1) open intervals that
are erased from [0,1] in the Cantor middle-third set construction are I(k,n) = (a(n)/3^k,
(1+a(n))/3^k), n=1..2^(k-1)."  Here a(n) is the n-th numerator in the list `cantorErased n` (step
k = n of the construction carried out on integer numerators).  `A055246Name` states that this
a(n) satisfies the name line for every step k, with Mathlib's `preCantorSet`. -/
def a055246 (n : ℕ) : ℕ := (cantorErased n).getD (n - 1) 0

/-- The set of the rule in the comment of A055246: a(1) = 1, and if x is in it then so are 3x-2
and 3x+4. -/
inductive Gen055246 : ℕ → Prop
  | one : Gen055246 1
  | left {x : ℕ} : Gen055246 x → Gen055246 (3 * x - 2)
  | right {x : ℕ} : Gen055246 x → Gen055246 (3 * x + 4)

/-- PROVED.  The three conjectures in the formula lines of A191107, for every n >= 1:
"a(n) = 3*A003278(n) - 2 = (A055246(n) + 1)/2" (L. Edson Jeffery, Nov 25 2015),
"a(n) = A190640(n)/2" (Michel Marcus, Aug 24 2016),
"a(n) = A003278(2n-1)" (Arie Bos, Aug 07 2022).
Subtraction and division are those of the natural numbers; `A191107Exact` gives the same
identities without them. -/
def A191107Main : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    a191107 n = 3 * a003278 n - 2 ∧ a191107 n = (a055246 n + 1) / 2 ∧
      a191107 n = a190640 n / 2 ∧ a191107 n = a003278 (2 * n - 1)

/-- PROVED.  The identities of `A191107Main` without subtraction or division:
a(n) + 2 = 3*A003278(n), 2*a(n) = A055246(n) + 1 = A190640(n), for n >= 1. -/
def A191107Exact : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    a191107 n + 2 = 3 * a003278 n ∧ 2 * a191107 n = a055246 n + 1 ∧
      2 * a191107 n = a190640 n

/-- PROVED.  `a055246` satisfies the name line of A055246: for every step k >= 1, the set erased
from [0,1] at step k (Mathlib's `preCantorSet (k-1)` minus `preCantorSet k`) is the union of the
open intervals (a(n)/3^k, (1+a(n))/3^k), n = 1..2^(k-1). -/
def A055246Name : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    preCantorSet (k - 1) \ preCantorSet k =
      ⋃ n ∈ Finset.Icc 1 (2 ^ (k - 1)),
        Set.Ioo ((a055246 n : ℝ) / 3 ^ k) ((1 + (a055246 n : ℝ)) / 3 ^ k)

/-- PROVED.  The two conjectures of L. Edson Jeffery in A055246, for every n >= 1:
(comment, Nov 17 2015) "this increasing sequence is generated by the rules: a(1) = 1, and if x is
in the sequence, then 3*x-2 and 3*x+4 are also in the sequence";
(formula, Nov 25 2015) "a(n) = 2*A191107(n) - 1 = 6*A003278(n) - 5 = (a((2*n-1)*2^(k-1))+2)/3^k,
k>0". -/
def A055246Main : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    a055246 n = Nat.nth Gen055246 (n - 1) ∧ a055246 n = 2 * a191107 n - 1 ∧
      a055246 n = 6 * a003278 n - 5 ∧
      ∀ k : ℕ, 0 < k → a055246 n = (a055246 ((2 * n - 1) * 2 ^ (k - 1)) + 2) / 3 ^ k

/-- PROVED.  The last identity of `A055246Main` without division:
a((2n-1)*2^(k-1)) + 2 = 3^k * a(n) for n >= 1 and k > 0. -/
def A055246Pow : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 0 < k → a055246 ((2 * n - 1) * 2 ^ (k - 1)) + 2 = 3 ^ k * a055246 n

end Cantor

/-! ## A000531 -/
namespace A000531

/-- A000531 (offset 1) by the first formula line of the entry, "a(n) = ((2n+1)!/((n!)^2)-4^n)/2"
(Simon Norton), with natural-number division and subtraction.  This is NOT the name line
("Maximum number of (2n + 1)-sided cyclic polygons with specified side lengths"), which is not a
definition that can be written down formally as it stands. -/
def a (n : ℕ) : ℕ := ((2 * n + 1).factorial / (n.factorial) ^ 2 - 4 ^ n) / 2

/-- PROVED.  Formula line of A000531: "(Conjecture) a(n)=2^(2*n)*sum_{k=1..n}
cos(k*Pi/(2*n+1))^2*n" (L. Edson Jeffery, Jan 21 2012), read with exponent 2n: for n >= 1,
a(n) = 2^(2n) * Sum_{k=1..n} cos(k*Pi/(2n+1))^(2n). -/
def Jeffery : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (a n : ℝ) = 2 ^ (2 * n) *
      ∑ k ∈ Finset.Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ (2 * n)

/-- PROVED.  The same formula with "^2*n" read literally as (cos(...)^2)*n holds only for
n = 1. -/
def PrintedFormIff : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((a n : ℝ) = 2 ^ (2 * n) *
      ∑ k ∈ Finset.Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ 2 * n
      ↔ n = 1)

end A000531

/-! ## A193679 -/
namespace A193679

/-- A193679 (offset 1) by the second formula line of the entry, "a(n) = product(p^(phi(n)/(p-1)),
p prime dividing n), n>=2, a(1)=1".  The name line ("Sequence related to discriminant of
cyclotomic polynomials A004124") is not a definition, and the equality with the first formula
line, n^phi(n)/abs(discriminant(Phi(n,x))), is not proved here. -/
def a (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (Nat.totient n / (p - 1))

/-- PROVED.  The consequence named in the formula line of A193679 (Benedict W. J. Irwin, Jul 14
2018), "a(n) = exp(Sum_{d|n} Lambda(d)*phi(n/d))", in the form
log a(n) = Sum_{d | n} Lambda(d) * phi(n/d), with Mathlib's von Mangoldt function.  (The Dirichlet
generating function itself, -zeta(s-1)*zeta'(s)/zeta(s)^2, is not stated here as an identity of
Dirichlet series.) -/
def LogFormula : Prop :=
  ∀ n : ℕ, Real.log (a n) =
    ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * (Nat.totient (n / d) : ℝ)

/-- PROVED.  Not a statement of the entry: the growth of the product of the terms.  With
K = -zeta'(2)/(2*zeta(2)^2): there is a constant C such that
|Sum_{1 <= n <= X} log a(n) - K*X^2| <= C * X * log(2X)^2 for every real X >= 1, and
(Product_{n=1..N} a(n))^(1/N^2) tends to exp(K). -/
def Growth : Prop :=
  ∃ K₀ : ℝ, (K₀ : ℂ) = -deriv riemannZeta 2 / (2 * riemannZeta 2 ^ 2) ∧
    (∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      |∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Real.log (a n) - K₀ * X ^ 2| ≤ C * X * Real.log (2 * X) ^ 2) ∧
    Filter.Tendsto (fun N : ℕ => (∏ n ∈ Finset.Ioc 0 N, (a n : ℝ)) ^ (1 / (N : ℝ) ^ 2))
      Filter.atTop (nhds (Real.exp K₀))

end A193679

/-! ## A190314 (partial) -/
namespace A190314

open Nat in
/-- A190314 (offset 0) by the formula line "a(n) = Sum_{k=1..n} (k-1)!*C(n,k)*n^(n-k)" (Geoffrey
Critzer, Dec 26 2012).  This is NOT the name line ("The number of cycles in the digraph
representation of all endofunctions on {1,2,...,n}"); that the two agree is not proved here. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, (k - 1)! * n.choose k * n ^ (n - k)

open Nat in
/-- PARTIAL.  The entry's second conjecture of Velin Yanev (Apr 14 2024) is
"a(n) = (e^n)*Gamma(n) + (n^n)*(n*hypergeom([1, 1], [2, n + 2], n)/(n + 1) -
((-1)^n)*Gamma(n)*Gamma(1 - n, -n) + log(n) - polygamma(n) - 1/n + i*Pi) for n > 0".
What is proved is only the following identity between a finite sum and convergent series, for
n >= 1:
a(n) = n^n * ( e^n * Sum_{k=0..n-1} k!/n^(k+1) - Sum_{k>=1} n^k/(k*k!) - H(n)
               + Sum_{k>=1} n^k/(k*(n+1)_k) ),
with H(n) = 1 + 1/2 + ... + 1/n and (n+1)_k = (n+1)(n+2)...(n+k) (the two series are indexed
below by k+1, k = 0, 1, 2, ...).
NOT proved: that the closed form of the conjecture (incomplete Gamma function on its branch cut,
hypergeometric 2F2, digamma, the i*Pi term) equals the right-hand side above; these functions
are not all in Mathlib.  So the conjecture itself is not proved here. -/
def SeriesIdentity : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (a n : ℝ) = (n : ℝ) ^ n *
      (Real.exp n * ∑ k ∈ Finset.range n, (k ! : ℝ) / (n : ℝ) ^ (k + 1)
        - ∑' k : ℕ, (n : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1)! : ℝ))
        - ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)
        + ∑' k : ℕ, (n : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((n + 1).ascFactorial (k + 1) : ℝ)))

end A190314

/-! ## Negative Pell equation (shared by A399491 and A399755) -/
namespace NegPell

/-- `z = x + y sqrt d` (an element of Mathlib's `ℤ√d`) with `x, y > 0` and `x^2 - d y^2 = -1`. -/
def PosSol (d : ℤ) (z : ℤ√d) : Prop := 0 < z.re ∧ 0 < z.im ∧ z.norm = -1

/-- The least positive solution of `x^2 - d y^2 = -1` (least `x`). -/
def IsLeast (d : ℤ) (η : ℤ√d) : Prop := PosSol d η ∧ ∀ z, PosSol d z → η.re ≤ z.re

/-- P i u = P_(2i+1)(u), where P_1(u) = u, P_3(u) = 4u^3 + 3u and
P_(j+4)(u) = (4u^2 + 2)*P_(j+2)(u) - P_j(u).  By `A399755.PEqSinh`,
P_j(u) = sinh(j*arsinh(u)). -/
def P : ℕ → ℤ → ℤ
  | 0, u => u
  | 1, u => 4 * u ^ 3 + 3 * u
  | (i + 2), u => (4 * u ^ 2 + 2) * P (i + 1) u - P i u

end NegPell

/-! ## A399491 -/
namespace A399491

/-- A399491 (offset 1), name line: "The smallest integer m > n such that (n^2+1)*(m^2+1) is a
perfect square." -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}

/-- PROVED.  Not a conjecture of the entry: a formula for a(n).  Let n >= 1, n^2 + 1 = d*f^2
with d squarefree, and let eta be the least positive solution of u^2 - d*v^2 = -1 in Z[sqrt d].
Then for every j with n + f*sqrt(d) = eta^j: j is odd, a(n) is the rational part of eta^(j+2),
a(n) = 4n^3 + 3n if j = 1, and a(n) < 4n^3 + 3n if j >= 3. -/
def Formula : Prop :=
  ∀ {n d f : ℕ}, 0 < n → Squarefree d → n ^ 2 + 1 = d * f ^ 2 →
    ∀ {η : ℤ√(d : ℤ)}, NegPell.IsLeast (d : ℤ) η →
      ∀ j : ℕ, (⟨n, f⟩ : ℤ√(d : ℤ)) = η ^ j →
        Odd j ∧ (a n : ℤ) = (η ^ (j + 2)).re ∧ (j = 1 → a n = 4 * n ^ 3 + 3 * n)
          ∧ (3 ≤ j → a n < 4 * n ^ 3 + 3 * n)

/-- PROVED.  Such an exponent exists: with n, d, f, eta as in `Formula`, there is an odd j with
n + f*sqrt(d) = eta^j, and a(n) is the rational part of eta^(j+2). -/
def ExistsExponent : Prop :=
  ∀ {n d f : ℕ}, 0 < n → Squarefree d → n ^ 2 + 1 = d * f ^ 2 →
    ∀ {η : ℤ√(d : ℤ)}, NegPell.IsLeast (d : ℤ) η →
      ∃ j : ℕ, Odd j ∧ (⟨n, f⟩ : ℤ√(d : ℤ)) = η ^ j ∧ (a n : ℤ) = (η ^ (j + 2)).re

/-- PROVED.  First comment of the entry: "a(n) <= 4*n^3+3*n", for n >= 1. -/
def UpperBound : Prop := ∀ {n : ℕ}, 0 < n → a n ≤ 4 * n ^ 3 + 3 * n

end A399491

/-! ## A399755 (partial) -/
namespace A399755

/-- The integer solutions (x, y) of x^2 - (k^2+1)*(y^2+1) = 0. -/
abbrev Sol (k : ℤ) : Type := {p : ℤ × ℤ // p.1 ^ 2 - (k ^ 2 + 1) * (p.2 ^ 2 + 1) = 0}

/-- Two solutions are in the same class when the second arises from the first by
x' + y' sqrt(D) = (x + y sqrt(D)) (a + b sqrt(D)) with a^2 - D b^2 = 1, D = k^2 + 1. -/
def Rel (k : ℤ) (p q : Sol k) : Prop :=
  ∃ a b : ℤ, a ^ 2 - (k ^ 2 + 1) * b ^ 2 = 1 ∧
    q.1.1 = a * p.1.1 + (k ^ 2 + 1) * b * p.1.2 ∧ q.1.2 = b * p.1.1 + a * p.1.2

/-- The number of classes of integer solutions of x^2 - (k^2+1)*(y^2+1) = 0.  The name line of
A399755 is "Numbers k such that the generalized Pell equation x^2-(k^2+1)*(y^2+1) = 0 has more
than one fundamental solution in (x, y)".  The entry does not define "fundamental solution"; in
the statements below the number of fundamental solutions is READ as this number of classes.  That
reading is a choice made here, not a statement of the entry. -/
noncomputable def classCount (k : ℤ) : ℕ := Nat.card (Quot (Rel k))

/-- PARTIAL (see `TermIff` for what the four statements of this entry leave open).
Class count: let k >= 1, k^2 + 1 = d*s^2 with d squarefree and s > 0, eta the least positive
solution of u^2 - d*v^2 = -1, and k + s*sqrt(d) = eta^e.  Then there are exactly e classes. -/
def ClassCount : Prop :=
  ∀ {k s d : ℤ} {e : ℕ}, 0 < k → 0 < s → Squarefree d → k ^ 2 + 1 = d * s ^ 2 →
    ∀ {η : ℤ√d}, NegPell.IsLeast d η → (⟨k, s⟩ : ℤ√d) = η ^ e → classCount k = e

/-- PARTIAL.  For every k >= 1 the data d, s, eta, e of `ClassCount` exist. -/
def ExistsData : Prop :=
  ∀ {k : ℤ}, 0 < k →
    ∃ (d s : ℤ) (η : ℤ√d) (e : ℕ), 0 < s ∧ Squarefree d ∧ k ^ 2 + 1 = d * s ^ 2 ∧
      NegPell.IsLeast d η ∧ (⟨k, s⟩ : ℤ√d) = η ^ e

/-- PARTIAL.  P_(2i+1)(u) = sinh((2i+1)*arsinh(u)) for the polynomials `NegPell.P`. -/
def PEqSinh : Prop :=
  ∀ (i : ℕ) (u : ℤ),
    (NegPell.P i u : ℝ) = Real.sinh (((2 * i + 1 : ℕ) : ℝ) * Real.arsinh u)

/-- PARTIAL.  Description of the terms, under the reading of `classCount`: for k >= 1 there is
more than one class if and only if k = P_j(u) for some integer u >= 1 and some odd j = 2i+1 >= 3.
NOT proved for this entry: that the number of classes is the number of "fundamental solutions" in
the sense intended by the entry (no definition is given there); the counting function
-Sum mu(j)*floor(sinh(arsinh(x)/j)) and the asymptotic a(n) ~ 4*n^3 of the draft comment; and no
term of the entry's data is checked. -/
def TermIff : Prop :=
  ∀ {k : ℤ}, 0 < k →
    (1 < classCount k ↔ ∃ i : ℕ, 1 ≤ i ∧ ∃ u : ℤ, 0 < u ∧ k = NegPell.P i u)

end A399755

/-! ## A372297 -/
namespace A372297

/-- The partner position of `x` at stage `p`: T[p] exchanges the positions p(2i-1) and p(2i) if p
is prime, and is the identity otherwise. -/
def move (p x : ℕ) : ℕ :=
  if p.Prime ∧ p ∣ x then
    if (x / p) % 2 = 1 then x + p else x - p
  else x

/-- The sequence B(k) of the name line of A372297: "B(k) = T[k](B(k-1)), where B(1) =
(1,2,3,4,5,...) and T[k] is the transformation that permutes the entries k(2i-1) and k(2i) for
all positive integers i, if k is prime."  `B k j` is the entry at position j of B(k); B(0) = B(1)
is the identity. -/
def B : ℕ → ℕ → ℕ
  | 0, j => j
  | k + 1, j => B k (move (k + 1) j)

/-- A372297 (offset 1), name line: "Limit of the recursion B(k) = T[k](B(k-1))".  By `Stable`
the entry at position n no longer changes after stage n, so the limit is a(n) = B(n)(n). -/
def a (n : ℕ) : ℕ := B n n

/-- The criterion: 8 <= n, 4 | n, and there is a prime p > 2 with p + 2 prime, p | n - 2,
p + 2 | n, no prime r with 2 < r < p dividing n - 2, and no prime r > p + 2 dividing n.
By `CritMeaning`, then p = lpf((n-2)/2) and p + 2 = gpf(n). -/
def Crit (n : ℕ) : Prop :=
  8 ≤ n ∧ 4 ∣ n ∧ ∃ p, p.Prime ∧ 2 < p ∧ (p + 2).Prime ∧ p ∣ n - 2 ∧ p + 2 ∣ n ∧
    (∀ r, 2 < r → r < p → r.Prime → ¬ r ∣ n - 2) ∧ (∀ r, p + 2 < r → r.Prime → ¬ r ∣ n)

/-- PROVED.  The limit exists: B(k)(j) = B(j)(j) for all k >= j >= 1. -/
def Stable : Prop := ∀ j k : ℕ, 0 < j → j ≤ k → B k j = B j j

/-- PROVED.  Not a statement of the entry: the fixed points.  For n >= 1, a(n) = n if and only if
n = 1 or n satisfies `Crit`. -/
def FixedPoints : Prop := ∀ n : ℕ, 0 < n → (a n = n ↔ n = 1 ∨ Crit n)

/-- PROVED.  The criterion in terms of least and greatest prime factors: if `Crit n` then 4 | n,
n >= 8, lpf((n-2)/2) + 2 is a prime dividing n, and every prime dividing n is at most
lpf((n-2)/2) + 2, i.e. gpf(n) = lpf((n-2)/2) + 2. -/
def CritMeaning : Prop :=
  ∀ {n : ℕ}, Crit n →
    4 ∣ n ∧ 8 ≤ n ∧ (((n - 2) / 2).minFac + 2).Prime ∧ ((n - 2) / 2).minFac + 2 ∣ n ∧
      ∀ r, r.Prime → r ∣ n → r ≤ ((n - 2) / 2).minFac + 2

end A372297

/-! ## A400252 -/
namespace A400252

/-- The loop of the PARI program for A276086 in the entry A380459, started at the `k`-th prime
(`Nat.nth Nat.Prime 0 = 2`): m = 1; while n > 0: m *= p^(n mod p), n = floor(n/p), p = next
prime. -/
noncomputable def aux (k n : ℕ) : ℕ :=
  if h : n = 0 then 1
  else Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) * aux (k + 1) (n / Nat.nth Nat.Prime k)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt

/-- A276086, "Primorial base exp-function", by the PARI program just described. -/
noncomputable def A276086 (n : ℕ) : ℕ := aux 0 n

/-- A349394, name line: "a(p^e) = p^(e-1) for prime powers, a(n) = 0 for all other n". -/
noncomputable def A349394 (n : ℕ) : ℕ :=
  if IsPrimePow n then n.minFac ^ (n.factorization n.minFac - 1) else 0

/-- A380459, name line: "a(n) = Product_{d|n} A276086(n/d)^A349394(d)." -/
noncomputable def A380459 (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, A276086 (n / d) ^ A349394 d

/-- A400252 (offset 1), name line: "The exponent of the highest power of 2 dividing
A380459(n)." -/
noncomputable def a (n : ℕ) : ℕ := padicValNat 2 (A380459 n)

/-- `n` is the position of a strict record: a(m) < a(n) for all 1 <= m < n (so n = 1 is a
record). -/
def IsRecord (n : ℕ) : Prop := ∀ m, 1 ≤ m → m < n → a m < a n

/-- PROVED.  Comment of A400252: "Question: Does A006899\{3, 9} give the positions of records in
this sequence?" (A006899: numbers of the form 2^i or 3^j).  Answer: yes.  For n >= 1, n is the
position of a strict record if and only if n = 1, or n = 2^j with j >= 1, or n = 3^r with
r >= 3. -/
def Records : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (IsRecord n ↔ n = 1 ∨ (∃ j, 1 ≤ j ∧ n = 2 ^ j) ∨ (∃ r, 3 ≤ r ∧ n = 3 ^ r))

end A400252

/-! ## A164661 -/
namespace A164661

open Polynomial Polynomial.Chebyshev

/-- PROVED.  The integrals Integral_{x=0..1} T_n(x) dx of the name line of A164661 ("Definite
integral of Chebyshev polynomials of the first kind: Integral_{x=0..1} T(n,x)") are rational
numbers; A164661(n), offset 0, is the denominator of the n-th of them. -/
def IntegralsRational : Prop :=
  ∃ r : ℕ → ℚ, ∀ n, (r n : ℝ) = ∫ x in (0 : ℝ)..1, (T ℝ (n : ℤ)).eval x

/-- PROVED.  Not a statement of the entry.  If r(n) is the rational value of
Integral_{x=0..1} T_n(x) dx, so that A164661(n) = denominator of r(n), then for N >= 1
lcm(a(0), ..., a(N)) = 2 * lcm(1, 3, 5, ..., 2*floor(N/2)+1). -/
def LcmDenominators : Prop :=
  ∀ r : ℕ → ℚ, (∀ n, (r n : ℝ) = ∫ x in (0 : ℝ)..1, (T ℝ (n : ℤ)).eval x) →
    ∀ N : ℕ, 1 ≤ N →
      (Finset.range (N + 1)).lcm (fun n => (r n).den) =
        2 * (Finset.range (N / 2 + 1)).lcm (fun i => 2 * i + 1)

end A164661

/-! ## A085640 -/
namespace A085640

open Polynomial Polynomial.Chebyshev

/-- A085640 (offset 1), name line: "Resultant of the polynomial x^3-1 and the Chebyshev
polynomial of the first kind T_n(x)." -/
noncomputable def a (n : ℕ) : ℤ := resultant (X ^ 3 - 1 : ℤ[X]) (T ℤ (n : ℤ))

/-- PROVED.  Not a statement of the entry: a(n) = (T_n(1 + sqrt 3) + T_n(1 - sqrt 3))/2, for all
n >= 0. -/
def Formula : Prop :=
  ∀ n : ℕ, ((a n : ℤ) : ℝ) =
    ((T ℝ (n : ℤ)).eval (1 + Real.sqrt 3) + (T ℝ (n : ℤ)).eval (1 - Real.sqrt 3)) / 2

/-- PROVED.  Not a statement of the entry: a(m) divides a(j*m) for every odd j. -/
def DvdOfOdd : Prop := ∀ m j : ℕ, Odd j → a m ∣ a (j * m)

end A085640

/-! ## A174169 and A174171 -/
namespace A174169

open PowerSeries

/-- PROVED.  The name line of A174169 ("A generalized Chebyshev transform of the Motzkin numbers
A001006") does not determine the sequence by itself, and the g.f. line of the entry is the one
being corrected, so the sequence is taken from the entry's recurrence (Seiichi Manyama, Oct 17
2025): a(0) = a(1) = 1, a(n) = a(n-1) - 3*a(n-2) + Sum_{k=0..n-2} a(k)*a(n-2-k); the Motzkin
numbers M from their recurrence M(0) = M(1) = 1, M(n) = M(n-1) + Sum_{k=0..n-2} M(k)*M(n-2-k).
Statement: the g.f. of a is M(x/H)/H with H = 1 + 3*x^2 (`Hinv` is the power series 1/H).
The entry prints "(1/(1+3x))*M(x/(1+3x^2))"; the statement proved has 1/(1+3x^2) as the
prefactor. -/
def Gf : Prop :=
  ∀ a M : ℕ → ℤ, a 0 = 1 → a 1 = 1 →
    (∀ n, a (n + 2) = a (n + 1) - 3 * a n + ∑ k ∈ Finset.range (n + 1), a k * a (n - k)) →
    M 0 = 1 → M 1 = 1 →
    (∀ n, M (n + 2) = M (n + 1) + ∑ k ∈ Finset.range (n + 1), M k * M (n - k)) →
    ∀ Hinv : ℤ⟦X⟧, (1 + 3 * X ^ 2) * Hinv = 1 →
      mk a = (mk M).subst (X * Hinv) * Hinv

end A174169

namespace A174171

open PowerSeries

/-- PROVED.  As for A174169: the sequence of A174171 is taken from the entry's recurrence (Ilya
Gutkovskiy, Nov 09 2021), a(0) = a(1) = 1, a(n) = a(n-1) + 2*a(n-2) + Sum_{k=0..n-2}
a(k)*a(n-k-2), and M is the Motzkin sequence.  Statement: the g.f. of a is M(x/H)/H with
H = 1 - 2*x^2.  The entry prints "(1/(1-2*x))*M(x/(1-2*x^2))"; the statement proved has
1/(1-2*x^2) as the prefactor. -/
def Gf : Prop :=
  ∀ a M : ℕ → ℤ, a 0 = 1 → a 1 = 1 →
    (∀ n, a (n + 2) = a (n + 1) + 2 * a n + ∑ k ∈ Finset.range (n + 1), a k * a (n - k)) →
    M 0 = 1 → M 1 = 1 →
    (∀ n, M (n + 2) = M (n + 1) + ∑ k ∈ Finset.range (n + 1), M k * M (n - k)) →
    ∀ Hinv : ℤ⟦X⟧, (1 - 2 * X ^ 2) * Hinv = 1 →
      mk a = (mk M).subst (X * Hinv) * Hinv

end A174171

/-! ## A004123 and A301921 -/
namespace Bala

open PowerSeries

/-- The exponent of the group of units of Z/kZ, i.e. the Carmichael function A002322(k).  It
divides phi(k). -/
noncomputable def lam (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

/-- PROVED.  Second part of the comment of Peter Bala (Jul 08 2022) in A004123: "More generally,
we conjecture that the same property holds for integer sequences having an e.g.f. of the form
G(exp(x) - 1), where G(x) is an integral power series."  Statement: if G has integer coefficients
and a(n) = n! [x^n] G(exp(x)-1), then for every k >= 1, a(n + lam(k)) == a(n) (mod k) for all n
at least the largest exponent in the prime factorization of k. -/
def General : Prop :=
  ∀ (G : ℤ⟦X⟧) (a : ℕ → ℤ),
    (∀ n, (a n : ℚ) = (n.factorial : ℚ) *
      coeff n ((G.map (Int.castRingHom ℚ)).subst (exp ℚ - 1))) →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + lam k) ≡ a n [ZMOD k]

/-- PROVED.  The same with the period phi(k) of the entry. -/
def GeneralTotient : Prop :=
  ∀ (G : ℤ⟦X⟧) (a : ℕ → ℤ),
    (∀ n, (a n : ℚ) = (n.factorial : ℚ) *
      coeff n ((G.map (Int.castRingHom ℚ)).subst (exp ℚ - 1))) →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + Nat.totient k) ≡ a n [ZMOD k]

/-- The sequence a (offset 1) is A004123 in the sense of the entry's formula line "E.g.f. for
sequence with offset 0: 1/(3-2*exp(x))": F*(3 - 2*exp(x)) = 1 and a(n) = (n-1)! [x^(n-1)] F for
n >= 1.  This is NOT the name line ("Number of generalized weak orders on n points"). -/
def IsA004123 (a : ℕ → ℤ) : Prop :=
  ∃ F : ℚ⟦X⟧, F * (3 - 2 * exp ℚ) = 1 ∧
    ∀ n, 1 ≤ n → (a n : ℚ) = ((n - 1).factorial : ℚ) * coeff (n - 1) F

/-- PROVED.  An integer sequence with the e.g.f. of A004123 exists. -/
def A004123Exists : Prop := ∃ a : ℕ → ℤ, IsA004123 a

/-- PROVED.  First part of the comment of Peter Bala (Jul 08 2022) in A004123: "Conjecture: Let k
be a positive integer. The sequence obtained by reducing a(n) modulo k is eventually periodic
with the period dividing phi(k) = A000010(k)."  Statement: for k >= 1,
a(n + lam(k)) == a(n) (mod k) and a(n + phi(k)) == a(n) (mod k) for all n >= 1 such that n - 1 is
at least the largest exponent in the prime factorization of k. -/
def A004123Periodic : Prop :=
  ∀ a : ℕ → ℤ, IsA004123 a →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), 1 ≤ n → (∀ p, k.factorization p ≤ n - 1) →
      a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k]

/-- Convergents of the continued fraction of the name line of A301921, over ℚ:
`cfQ v d m = 1/(1 - v^m/(1 - v^(m+1)/( ... /(1 - v^(m+d-1)))))` (d levels). -/
noncomputable def cfQ (v : ℚ⟦X⟧) : ℕ → ℕ → ℚ⟦X⟧
  | 0, _ => 1
  | d + 1, m => (1 - v ^ m * cfQ v d (m + 1))⁻¹

/-- The sequence a (offset 0) is A301921 in the sense of its name line, "Expansion of e.g.f.
1/(1 - (exp(x) - 1)/(1 - (exp(x) - 1)^2/(1 - (exp(x) - 1)^3/(1 - ...)))), a continued fraction",
the infinite continued fraction being read as the coefficientwise limit of its convergents: for
every n, a(n) = n! [x^n] (convergent with d levels) for all sufficiently large d. -/
def IsA301921 (a : ℕ → ℤ) : Prop :=
  ∀ n, ∃ d0, ∀ d, d0 ≤ d →
    (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1)

/-- PROVED.  The limit exists and has integer values: there is an integer sequence a with
`IsA301921 a`. -/
def A301921Exists : Prop := ∃ a : ℕ → ℤ, IsA301921 a

/-- PROVED.  Comment of Peter Bala (Aug 19 2025) in A301921: "Conjecture: Let k be a positive
integer. The sequence obtained by reducing a(n) modulo k is eventually periodic with the period
dividing phi(k) = A000010(k)."  Statement: for k >= 1, a(n + lam(k)) == a(n) (mod k) and
a(n + phi(k)) == a(n) (mod k) for all n at least the largest exponent in the prime factorization
of k. -/
def A301921Periodic : Prop :=
  ∀ a : ℕ → ℤ, IsA301921 a →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k]

end Bala

/-! ## A394429 -/
namespace A394429

/-- The map of the name line of A394429, "x -> A257850(x) + A257297(x)", in base 10:
A257297(x) = (initial digit of x) * (x with initial digit removed) and
A257850(x) = floor(x/10) * (x mod 10). -/
def decimalMap (x : ℕ) : ℕ :=
  let place := 10 ^ Nat.log 10 x
  (x / place) * (x % place) + (x % 10) * (x / 10)

/-- `x` returns to itself after exactly `m` steps of the map, and not before: x lies on a cycle
of exact length m. -/
def FirstReturn (x m : ℕ) : Prop :=
  0 < m ∧ decimalMap^[m] x = x ∧ ∀ i, 0 < i → i < m → decimalMap^[i] x ≠ x

/-- Above every bound there is an integer on a cycle of exact length `m`. -/
def ArbitrarilyLargeStarts (m : ℕ) : Prop := ∀ B, ∃ x, B < x ∧ FirstReturn x m

/-- PROVED.  Comment of A394429: "There are infinitely many m-cycles for m < 7. [...] Are there
any longer cycles?"  Answer for the lengths 7 to 12 only: for each m = 7, 8, 9, 10, 11, 12 and
every bound B there is an integer x > B lying on a cycle of exact length m (hence infinitely many
such cycles).  Nothing is stated for m >= 13. -/
def Lengths7To12 : Prop :=
  ArbitrarilyLargeStarts 7 ∧ ArbitrarilyLargeStarts 8 ∧ ArbitrarilyLargeStarts 9 ∧
    ArbitrarilyLargeStarts 10 ∧ ArbitrarilyLargeStarts 11 ∧ ArbitrarilyLargeStarts 12

end A394429

/-! ## A395621 (partial) -/
namespace A395621

/-- PARTIAL.  Comment of A395621 (name line: "Nonsquare integers k > 0 such that there is a
nonsquare integer 0 < m < k such that sqrt(k) + sqrt(m) is closer to an integer than for all
smaller nonsquare k > m > 0"): "It appears that for all k = a(n), the least m < k that yields a
new record distance is also the only one to do so. Is that true, or else what is the first
exception?"
What is proved is only one step towards a positive answer: if k >= 9 is not a square, then at
most one positive integer m < k has sqrt(k) + sqrt(m) within less than 1/(3*sqrt(k)^3) of an
integer (written without division: 3*sqrt(k)^3 * |sqrt(k) + sqrt(m) - a| < 1 for an integer a).
NOT proved: that the record distance before a term k is below 1/(3*sqrt(k)^3) (the written proof
has this for k >= 1600), and the finite range k < 1600.  The sequence itself is not defined here,
and the question of the entry is not answered by this statement. -/
def UniqueChallenger : Prop :=
  ∀ (k m m' : ℕ) (a a' : ℤ), 9 ≤ k → ¬ IsSquare k → 0 < m → m < k → 0 < m' → m' < k →
    3 * Real.sqrt (k : ℝ) ^ 3 * |Real.sqrt (k : ℝ) + Real.sqrt (m : ℝ) - a| < 1 →
    3 * Real.sqrt (k : ℝ) ^ 3 * |Real.sqrt (k : ℝ) + Real.sqrt (m' : ℝ) - a'| < 1 →
    m = m'

end A395621

/-! ## A372864 (partial) -/
namespace A372864

/-- A008479(n), name line: "Number of numbers <= n with same prime factors as n." -/
def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => m.primeFactors = n.primeFactors)).card

/-- A372864 (offset 1), name line: "Numbers k such that A372720(k) = 0", where A372720(n) =
A000005(n) - A008479(n): n >= 1 and tau(n) = A008479(n). -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ n.divisors.card = f n

/-- PARTIAL.  Not a statement of the entry; a part of a longer description of the terms.  For
primes p < q and b >= 1: p*q^b is a term of A372864 if and only if b = 2 and p^4 < q < p^5, or
b = 4 and q^3 < p^4.
NOT proved (other parts of that description): the terms in which every prime factor occurs at
least four times, the list of cubeful terms, and the bound of six distinct prime divisors for
squareful terms.  Terms that are not of the form p*q^b are not classified here. -/
def TwoPrimes : Prop :=
  ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → ∀ b : ℕ, 0 < b →
    (IsTerm (p * q ^ b) ↔ (b = 2 ∧ p ^ 4 < q ∧ q < p ^ 5) ∨ (b = 4 ∧ q ^ 3 < p ^ 4))

/-- PARTIAL (same entry).  The sequence A372864 is infinite. -/
def Infinite : Prop := {n : ℕ | IsTerm n}.Infinite

end A372864

/-! ## A308247 (partial) -/
namespace A308247

/-- `d` is the difference of two positive integers all of whose prime factors are `< N`
(Mathlib's `Nat.smoothNumbers N`).  For N = 18 these are the 17-smooth numbers, and 17 =
prime(7). -/
def IsDiff (N d : ℕ) : Prop :=
  ∃ x ∈ Nat.smoothNumbers N, ∃ y ∈ Nat.smoothNumbers N, y + d = x

/-- PARTIAL.  A308247, name line: "a(n) is the least integer not the difference of two
prime(n)-smooth numbers" (offset 1; by the entry's data, least positive integer).  The comment of
the entry conjectures a(7) = 158857.
What is proved is only the lower bound a(7) >= 158857: every integer d with 1 <= d <= 158856 is
the difference of two 17-smooth positive integers.
NOT proved: that 158857 is not such a difference, so a(7) = 158857 is not proved; and nothing
about a(n) for n >= 8. -/
def LowerBound7 : Prop := ∀ d : ℕ, 0 < d → d < 158857 → IsDiff 18 d

end A308247

/-! ## A396911 (conditional, partial) -/
namespace A396911

/-- The golden angle `π (3 - √5)` in radians (A131988). -/
noncomputable def θ : ℝ := Real.pi * (3 - Real.sqrt 5)

/-- First coordinate of the `k`-th point of the spiral of A396911: sqrt(k)*cos(k*theta). -/
noncomputable def x (k : ℕ) : ℝ := Real.sqrt k * Real.cos (k * θ)

/-- Second coordinate of the `k`-th point of the spiral: sqrt(k)*sin(k*theta). -/
noncomputable def y (k : ℕ) : ℝ := Real.sqrt k * Real.sin (k * θ)

/-- The `k`-th point as a complex number (the distance of `ℂ` is the Euclidean distance of the
plane). -/
noncomputable def pt (k : ℕ) : ℂ := ⟨x k, y k⟩

/-- The statement of the Gelfond–Schneider theorem, for the principal value of `a ^ b`: if a and
b are algebraic, a is not 0 or 1 and b is not rational, then a^b is transcendental.  This theorem
is not in Mathlib and is NOT proved in this project; it appears below only as a hypothesis. -/
def GelfondSchneider : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → a ≠ 0 → a ≠ 1 → IsAlgebraic ℚ b → (∀ q : ℚ, b ≠ (q : ℂ)) →
    Transcendental ℚ (a ^ b)

/-- CONDITIONAL on `GelfondSchneider`, and PARTIAL.  Comment of A396911 (Pontus von Brömssen, Jun
10 2026): "Can ties occur between multiple closest candidate points?"  The points are
(k^(1/2)*cos(k*theta), k^(1/2)*sin(k*theta)), k = 0, 1, 2, ..., theta the golden angle.
Statement: IF the Gelfond-Schneider theorem holds, then from any point P(h) two different other
points P(j), P(k) are never at the same distance.
NOT proved: the Gelfond-Schneider theorem (hypothesis); that a closest unvisited point exists at
each step of the walk.  The walk and the sequence a(n) are not defined here. -/
def NoTies : Prop :=
  GelfondSchneider → ∀ h j k : ℕ, j ≠ h → k ≠ h → j ≠ k → dist (pt h) (pt j) ≠ dist (pt h) (pt k)

/-- CONDITIONAL on `GelfondSchneider`.  The same with the squared distances written in
coordinates. -/
def NoTiesCoords : Prop :=
  GelfondSchneider → ∀ h j k : ℕ, j ≠ h → k ≠ h → j ≠ k →
    (x h - x j) ^ 2 + (y h - y j) ^ 2 ≠ (x h - x k) ^ 2 + (y h - y k) ^ 2

end A396911

end Statements
