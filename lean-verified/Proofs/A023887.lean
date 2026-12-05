/-
OEIS A023887, formula line (conjecture of Velin Yanev, Aug 24 2017):

  sigma_m(n) = sigma(n^m * rad(n)^(m-1)) / sigma(rad(n)^(m-1))   for n > 0 and m > 0,

where sigma_m(n) is the sum of the m-th powers of the divisors of n, sigma = sigma_1 = A000203
is the sum of the divisors, and rad = A007947 is the product of the distinct primes dividing n.

Proved here in three forms:
  * `A023887.yanev_mul`  : sigma_m(n) * sigma(rad(n)^(m-1)) = sigma(n^m * rad(n)^(m-1)),
  * `A023887.yanev`      : the quotient form over the natural numbers (the division is exact),
  * `A023887.yanev_rat`  : the quotient form over the rational numbers,
and `A023887.a_eq` is the case m = n for the sequence a(n) = sigma_n(n) of the entry itself.

`sigmaPow` and `rad` are defined below from the definitions in the OEIS; `sigmaPow_eq_sigma`
and `rad_eq_radical` identify them with Mathlib's `ArithmeticFunction.sigma` and
`UniqueFactorizationMonoid.radical`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A023887

open Finset ArithmeticFunction

/-- sigma_k(n): the sum of the k-th powers of the divisors of n. -/
def sigmaPow (k n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ k

/-- A007947: rad(n), the product of the distinct primes dividing n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A023887: a(n) = sigma_n(n), the sum of the n-th powers of the divisors of n. -/
def a (n : ℕ) : ℕ := sigmaPow n n

theorem sigmaPow_eq_sigma (k n : ℕ) : sigmaPow k n = sigma k n := by
  simp [sigmaPow, sigma_apply]

theorem rad_eq_radical (n : ℕ) : rad n = UniqueFactorizationMonoid.radical n :=
  (Nat.radical_eq_prod_primeFactors).symm

theorem rad_one : rad 1 = 1 := by simp [rad]

theorem rad_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : rad (p ^ e) = p := by
  simp [rad, Nat.primeFactors_prime_pow he hp]

theorem rad_mul {x y : ℕ} (h : Nat.Coprime x y) : rad (x * y) = rad x * rad y := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

theorem rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

/-- The prime-power case as an identity between geometric sums. -/
theorem geom_identity (x m : ℕ) (e : ℕ) :
    (∑ j ∈ range (e + 1), x ^ (j * m)) * (∑ i ∈ range m, x ^ i)
      = ∑ k ∈ range (m * (e + 1)), x ^ k := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ih, show m * (e + 1 + 1) = m * (e + 1) + m by ring,
      Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_add]
    congr 1
    ring

/-- Multiplicative form of the identity, for Mathlib's `sigma`. -/
theorem sigma_identity (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    sigma m n * sigma 1 (rad n ^ (m - 1)) = sigma 1 (n ^ m * rad n ^ (m - 1)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [rad_one]
  | prime_pow p e hp he =>
    rw [rad_prime_pow hp he.ne', ← pow_mul, ← pow_add, sigma_apply_prime_pow hp,
      sigma_apply_prime_pow hp, sigma_apply_prime_pow hp]
    simp only [mul_one]
    have h1 : m - 1 + 1 = m := by omega
    have h2 : e * m + (m - 1) + 1 = m * (e + 1) := by
      rw [add_assoc, h1]; ring
    rw [h1, h2]
    exact geom_identity p m e
  | coprime x y hx hy hxy ihx ihy =>
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hrx : Nat.Coprime (rad x) y := Nat.Coprime.coprime_dvd_left (rad_dvd x) hxy
    have hry : Nat.Coprime x (rad y) := Nat.Coprime.coprime_dvd_right (rad_dvd y) hxy
    have hrr : Nat.Coprime (rad x) (rad y) :=
      Nat.Coprime.coprime_dvd_left (rad_dvd x) hry
    have hc1 : Nat.Coprime (rad x ^ (m - 1)) (rad y ^ (m - 1)) := Nat.Coprime.pow _ _ hrr
    have hc2 : Nat.Coprime (x ^ m * rad x ^ (m - 1)) (y ^ m * rad y ^ (m - 1)) := by
      apply Nat.Coprime.mul_left
      · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ hxy) (Nat.Coprime.pow _ _ hry)
      · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ hrx) hc1
    have e1 : (x * y) ^ m * (rad x ^ (m - 1) * rad y ^ (m - 1))
        = (x ^ m * rad x ^ (m - 1)) * (y ^ m * rad y ^ (m - 1)) := by ring
    rw [rad_mul hxy, isMultiplicative_sigma.map_mul_of_coprime hxy, mul_pow (rad x),
      isMultiplicative_sigma.map_mul_of_coprime hc1, e1,
      isMultiplicative_sigma.map_mul_of_coprime hc2, ← ihx hx0, ← ihy hy0]
    ring

/-- For n, m >= 1: sigma_m(n) * sigma(rad(n)^(m-1)) = sigma(n^m * rad(n)^(m-1)). -/
theorem yanev_mul (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    sigmaPow m n * sigmaPow 1 (rad n ^ (m - 1)) = sigmaPow 1 (n ^ m * rad n ^ (m - 1)) := by
  simp only [sigmaPow_eq_sigma]
  exact sigma_identity m hm n hn

theorem sigmaPow_rad_pos (n k : ℕ) (hn : 0 < n) : 0 < sigmaPow 1 (rad n ^ k) := by
  rw [sigmaPow_eq_sigma]
  apply sigma_pos
  have : rad n ≠ 0 := by
    intro h
    have := rad_dvd n
    rw [h, zero_dvd_iff] at this
    omega
  exact pow_ne_zero _ this

/-- Yanev's conjecture: for n > 0 and m > 0,
sigma_m(n) = sigma(n^m * rad(n)^(m-1)) / sigma(rad(n)^(m-1)); the division is exact. -/
theorem yanev (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    sigmaPow 1 (rad n ^ (m - 1)) ∣ sigmaPow 1 (n ^ m * rad n ^ (m - 1)) ∧
    sigmaPow m n = sigmaPow 1 (n ^ m * rad n ^ (m - 1)) / sigmaPow 1 (rad n ^ (m - 1)) := by
  have h := yanev_mul n m hn hm
  have hpos := sigmaPow_rad_pos n (m - 1) hn
  refine ⟨Dvd.intro_left _ h, ?_⟩
  rw [← h, Nat.mul_div_cancel _ hpos]

/-- Yanev's conjecture as an equation between rational numbers. -/
theorem yanev_rat (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (sigmaPow m n : ℚ)
      = (sigmaPow 1 (n ^ m * rad n ^ (m - 1)) : ℚ) / (sigmaPow 1 (rad n ^ (m - 1)) : ℚ) := by
  have h := yanev_mul n m hn hm
  have hpos : (0 : ℚ) < (sigmaPow 1 (rad n ^ (m - 1)) : ℚ) := by
    exact_mod_cast sigmaPow_rad_pos n (m - 1) hn
  rw [eq_div_iff hpos.ne']
  exact_mod_cast h

/-- The case m = n: a(n) = sigma(n^n * rad(n)^(n-1)) / sigma(rad(n)^(n-1)) for n > 0. -/
theorem a_eq (n : ℕ) (hn : 0 < n) :
    a n = sigmaPow 1 (n ^ n * rad n ^ (n - 1)) / sigmaPow 1 (rad n ^ (n - 1)) :=
  (yanev n n hn hn).2

end A023887

#print axioms A023887.yanev_mul
#print axioms A023887.yanev
#print axioms A023887.yanev_rat
#print axioms A023887.a_eq
