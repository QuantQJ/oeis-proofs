import Mathlib

/-! Machine checks of three counterexamples to conjectures stated in the OEIS
    (A298211, A067873, A055040).  Everything is by kernel computation (`decide`). -/

namespace Counter

/-! ## A298211.  (x_m, y_m) with x_m + y_m √3 = (2 + √3)^m;  a(n) = least m > 0 with n ∣ y_m.
    Conjecture: a(k*q) = a(k)*p for every k > 0 and safe prime q = 2p+1 ≥ 11.
    Counterexample k = 19, q = 11, p = 5: a(19) = a(11) = a(209) = 5, not 25. -/

def step (v : ℕ × ℕ) : ℕ × ℕ := (2 * v.1 + 3 * v.2, v.1 + 2 * v.2)
def xy : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => step (xy m)
def y (m : ℕ) : ℕ := (xy m).2

/-- (x_m, y_m) really is the m-th power of 2 + √3: it solves x² - 3y² = 1 and follows the product rule. -/
theorem xy_pell : ∀ m, m < 8 → ((xy m).1 : ℤ) ^ 2 - 3 * ((xy m).2 : ℤ) ^ 2 = 1 := by decide

theorem y5 : y 5 = 209 := by decide
theorem y5_fact : (209 : ℕ) = 11 * 19 := by norm_num

/-- 5 is the least m > 0 with 19 ∣ y_m, with 11 ∣ y_m, and with 209 ∣ y_m. -/
theorem a19 : 19 ∣ y 5 ∧ ∀ m < 5, 0 < m → ¬ 19 ∣ y m := by decide
theorem a11 : 11 ∣ y 5 ∧ ∀ m < 5, 0 < m → ¬ 11 ∣ y m := by decide
theorem a209 : 209 ∣ y 5 ∧ ∀ m < 5, 0 < m → ¬ 209 ∣ y m := by decide
/-- So a(19*11) = 5 while a(19)*5 = 25, with 11 = 2*5+1 a safe prime. -/
theorem A298211_counterexample : Nat.Prime 11 ∧ Nat.Prime 5 ∧ 11 = 2 * 5 + 1 ∧ (5 : ℕ) ≠ 5 * 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## A067873.  x is a term if x² - D y² = 1 for more than one D other than x² - 1.
    Conjecture: for an even term e, Ω(e²-1) - ω(e²-1) > 2.  Counterexample e = 170. -/

theorem e170_fact : (170 : ℕ) ^ 2 - 1 = 3 ^ 2 * 13 ^ 2 * 19 := by norm_num
theorem e170_primes : Nat.Prime 3 ∧ Nat.Prime 13 ∧ Nat.Prime 19 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩
/-- 170 is a term: two values of D other than 170² - 1 = 28899. -/
theorem e170_term : (170 : ℤ) ^ 2 - 3211 * 3 ^ 2 = 1 ∧ (170 : ℤ) ^ 2 - 171 * 13 ^ 2 = 1 ∧
    (3211 : ℤ) ≠ 170 ^ 2 - 1 ∧ (171 : ℤ) ≠ 170 ^ 2 - 1 ∧ (3211 : ℤ) ≠ 171 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- the prime factorisation of 170² - 1, with multiplicity -/
theorem e170_perm : ([3, 3, 13, 13, 19] : List ℕ).Perm (170 ^ 2 - 1 : ℕ).primeFactorsList := by
  apply Nat.primeFactorsList_unique (by norm_num)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
open ArithmeticFunction in
/-- Ω(170² - 1) = 5 and ω(170² - 1) = 3, so Ω - ω = 2, which is not > 2. -/
theorem e170_Omega : cardFactors (170 ^ 2 - 1) = 5 ∧ cardDistinctFactors (170 ^ 2 - 1) = 3 := by
  constructor
  · rw [cardFactors_apply, ← e170_perm.length_eq]; rfl
  · rw [cardDistinctFactors_apply, ← e170_perm.dedup.length_eq]; decide

/-! ## A055040.  Numbers of the form 3^(2i+1)(3j+2).  Conjectured g.f.
    x(x+2)(x²+x+1)(x⁷+x³+1)/(x¹¹ - x¹⁰ - x + 1).  Its coefficients are 2, 5, 8, ...; even after
    multiplying by 3 the coefficient of x^61 is 492, while the 61st term is 486. -/

def pmul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length - 1)).map fun n =>
    ((List.range (n + 1)).map fun i => a.getD i 0 * b.getD (n - i) 0).sum
/-- numerator, lowest degree first -/
def num : List ℤ := pmul (pmul (pmul [0, 1] [2, 1]) [1, 1, 1]) [1, 0, 0, 1, 0, 0, 0, 1]
/-- power series coefficients of num / (1 - x - x^10 + x^11) -/
def coeffs : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    let c := coeffs n
    let g := fun k => if k ≤ n ∧ 0 < k then c.getD (n - k) 0 else 0
    c ++ [num.getD n 0 + g 1 + g 10 - g 11]

theorem num_eq : num = [0, 2, 3, 3, 3, 3, 3, 1, 2, 3, 3, 1] := by decide
theorem gf_start : (coeffs 6) = [0, 2, 5, 8, 11, 14] := by decide
theorem gf_61 : 3 * (coeffs 62).getD 61 0 = 492 := by decide +kernel

/-- 3-adic valuation with fuel, and membership test for A055040 -/
def v3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≠ 0 ∧ n % 3 = 0 then v3 f (n / 3) + 1 else 0
def mem (n : ℕ) : Bool := decide (0 < n ∧ v3 n n % 2 = 1 ∧ (n / 3 ^ v3 n n) % 3 = 2)

theorem mem_486 : mem 486 = true ∧ 486 = 3 ^ 5 * (3 * 0 + 2) := by decide
/-- exactly 61 terms are ≤ 486, so the 61st term is 486 ≠ 492. -/
theorem count_486 : ((List.range 487).filter mem).length = 61 := by decide +kernel
theorem data_start : (List.range 61).filter mem = [6, 15, 24, 33, 42, 51, 54, 60] := by decide

end Counter

#print axioms Counter.a209
#print axioms Counter.e170_Omega
#print axioms Counter.gf_61
#print axioms Counter.count_486
