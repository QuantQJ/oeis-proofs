/-
OEIS A000531 (offset 1): 1, 7, 38, 187, 874, ...

Statement proved here.  The conjectured formula of L. Edson Jeffery (Jan 21 2012) holds when
it is read with exponent 2n: for every n >= 1,
    a(n) = 2^(2n) * Sum_{k=1..n} cos(k*Pi/(2n+1))^(2n).
As printed in the entry, with "^2*n" read as (cos(...)^2)*n, the formula holds only for n = 1.

Definition used.  The name of the entry ("Maximum number of (2n+1)-sided cyclic polygons with
specified side lengths") is not a formal definition.  The sequence is taken from the first
formula of the entry, a(n) = ((2n+1)!/(n!)^2 - 4^n)/2 (Simon Norton), with the divisions read
as natural-number divisions; they are exact (see `two_mul_a` and `a_eq`).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A000531

open Finset

/-- A000531 by the formula of Simon Norton in the entry: `((2n+1)!/(n!)^2 - 4^n)/2`. -/
def a (n : ℕ) : ℕ := ((2 * n + 1).factorial / (n.factorial) ^ 2 - 4 ^ n) / 2

/-! ### The power sum of cosines -/

open Complex in
/-- `Sum_{k=0..N-1} cos(k*Pi/N)^(2m) = N * binomial(2m, m) / 4^m` for `m < N` (complex form). -/
theorem sum_cos_pow_complex (N m : ℕ) (hN : 0 < N) (hm : m < N) :
    ∑ k ∈ range N, (Complex.cos ((k : ℂ) * Real.pi / N)) ^ (2 * m)
      = N * ((2 * m).choose m : ℂ) / 4 ^ m := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  -- the base of the geometric sums
  set w : ℕ → ℂ := fun j => exp (2 * Real.pi * I * ((j : ℂ) - m) / N) with hw
  have h1 : ∀ k : ℕ, (Complex.cos ((k : ℂ) * Real.pi / N)) ^ (2 * m)
      = (1 / 4 ^ m) * ∑ j ∈ range (2 * m + 1), w j ^ k * ((2 * m).choose j : ℂ) := by
    intro k
    rw [Complex.cos, div_pow, add_pow]
    have h4 : (2 : ℂ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    rw [h4, div_eq_mul_one_div, mul_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ 2 * m := by
      have := mem_range.mp hj
      omega
    congr 1
    rw [hw]
    simp only
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast [Nat.cast_sub hj']
    field_simp
    ring
  have h2 : ∀ j ∈ range (2 * m + 1),
      ∑ k ∈ range N, w j ^ k = if j = m then (N : ℂ) else 0 := by
    intro j hj
    have hj' : j ≤ 2 * m := by
      have := mem_range.mp hj
      omega
    by_cases hjm : j = m
    · have : w j = 1 := by rw [hw]; simp [hjm]
      rw [this]
      simp [hjm]
    · simp only [hjm, ↓reduceIte]
      have hne : w j ≠ 1 := by
        intro h
        rw [hw] at h
        simp only at h
        rw [exp_eq_one_iff] at h
        obtain ⟨z, hz⟩ := h
        have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, I_ne_zero]
        have hz' : ((j : ℂ) - m) = z * N := by
          field_simp at hz
          rw [hz]; ring
        have hz'' : ((j : ℤ) - m) = z * N := by exact_mod_cast hz'
        have hdvd : (N : ℤ) ∣ ((j : ℤ) - m) := ⟨z, by rw [hz'']; ring⟩
        have habs : |(j : ℤ) - m| < N := by
          rw [abs_lt]
          constructor <;> omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd habs
        omega
      have hpow : w j ^ N = 1 := by
        rw [hw]
        simp only
        rw [← exp_nat_mul]
        have : (N : ℂ) * (2 * Real.pi * I * ((j : ℂ) - m) / N)
            = (((j : ℤ) - m : ℤ) : ℂ) * (2 * Real.pi * I) := by
          push_cast
          field_simp
        rw [this, exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hne, hpow]
      simp
  calc ∑ k ∈ range N, (Complex.cos ((k : ℂ) * Real.pi / N)) ^ (2 * m)
      = ∑ k ∈ range N, (1 / 4 ^ m) * ∑ j ∈ range (2 * m + 1), w j ^ k * ((2 * m).choose j : ℂ) :=
        sum_congr rfl (fun k _ => h1 k)
    _ = (1 / 4 ^ m) * ∑ j ∈ range (2 * m + 1), (∑ k ∈ range N, w j ^ k) * ((2 * m).choose j : ℂ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [sum_mul]
    _ = (1 / 4 ^ m) * ∑ j ∈ range (2 * m + 1),
          (if j = m then (N : ℂ) else 0) * ((2 * m).choose j : ℂ) := by
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [h2 j hj]
    _ = N * ((2 * m).choose m : ℂ) / 4 ^ m := by
        have hm' : m ∈ range (2 * m + 1) := by rw [mem_range]; omega
        simp only [ite_mul, zero_mul]
        rw [sum_ite_eq' (range (2 * m + 1)) m]
        simp only [hm', ↓reduceIte]
        ring

/-- `Sum_{k=0..N-1} cos(k*Pi/N)^(2m) = N * binomial(2m, m) / 4^m` for `m < N`. -/
theorem sum_cos_pow (N m : ℕ) (hN : 0 < N) (hm : m < N) :
    ∑ k ∈ range N, (Real.cos ((k : ℝ) * Real.pi / N)) ^ (2 * m)
      = N * ((2 * m).choose m : ℝ) / 4 ^ m := by
  apply Complex.ofReal_injective
  push_cast
  exact sum_cos_pow_complex N m hN hm

theorem sum_Icc_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- Folding the sum over `k = 0..2n` onto `k = 1..n`: the term `k = 0` is `1` and the terms `k`
and `2n+1-k` are equal. -/
theorem sum_fold (n m : ℕ) :
    ∑ k ∈ range (2 * n + 1), (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1 : ℕ))) ^ (2 * m)
      = 1 + 2 * ∑ k ∈ Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ (2 * m) := by
  set f : ℕ → ℝ := fun k => (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ (2 * m) with hf
  have hcast : ∀ k : ℕ, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1 : ℕ))) ^ (2 * m) = f k := by
    intro k; rw [hf]; push_cast; rfl
  simp only [hcast]
  have hf0 : f 0 = 1 := by rw [hf]; simp
  have hsym : ∀ k, k < n → f (n + k + 1) = f (n - k) := by
    intro k hk
    rw [hf]
    simp only
    have hk' : k ≤ n := hk.le
    have h : ((n + k + 1 : ℕ) : ℝ) * Real.pi / (2 * n + 1)
        = Real.pi - ((n - k : ℕ) : ℝ) * Real.pi / (2 * n + 1) := by
      push_cast [Nat.cast_sub hk']
      field_simp
      ring
    rw [h, Real.cos_pi_sub, pow_mul, pow_mul, neg_sq]
  rw [sum_range_succ', hf0, sum_Icc_eq_sum_range]
  have h2n : 2 * n = n + n := by ring
  rw [h2n, sum_range_add]
  have hrefl : ∑ k ∈ range n, f (n + k + 1) = ∑ k ∈ range n, f (k + 1) := by
    rw [← sum_range_reflect (fun k => f (k + 1)) n]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [hsym k hk]
    congr 1
    omega
  rw [hrefl]
  ring

/-! ### The sequence -/

theorem factorial_div (n : ℕ) :
    (2 * n + 1).factorial / (n.factorial) ^ 2 = (2 * n + 1) * (2 * n).choose n := by
  have h : (2 * n).choose n * n.factorial * (2 * n - n).factorial = (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have e : 2 * n - n = n := by omega
  rw [e] at h
  have h2 : (2 * n + 1).factorial = (2 * n + 1) * (2 * n).choose n * (n.factorial) ^ 2 := by
    rw [Nat.factorial_succ, ← h]; ring
  rw [h2]
  exact Nat.mul_div_cancel _ (by positivity)

/-- The divisions in Norton's formula are exact: `2*a(n) + 4^n = (2n+1)*binomial(2n,n)`. -/
theorem two_mul_a (n : ℕ) (hn : 1 ≤ n) : 2 * a n + 4 ^ n = (2 * n + 1) * (2 * n).choose n := by
  unfold a
  rw [factorial_div]
  have hle : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  have h2 : 2 ∣ (2 * n).choose n := by
    have := Nat.two_dvd_centralBinom_of_one_le hn
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  have h4 : 2 ∣ 4 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 * 4 ^ m, by ring⟩
  have hd : 2 ∣ (2 * n + 1) * (2 * n).choose n - 4 ^ n :=
    Nat.dvd_sub (Dvd.dvd.mul_left h2 _) h4
  rw [Nat.mul_div_cancel' hd]
  omega

theorem a_eq (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = ((2 * n + 1) * ((2 * n).choose n : ℝ) - 4 ^ n) / 2 := by
  have h := two_mul_a n hn
  have h' : (2 : ℝ) * a n + 4 ^ n = (2 * n + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast h
  linarith

/-- **Main theorem.** Jeffery's formula read with exponent `2n`: for `n ≥ 1`,
`a(n) = 2^(2n) * Sum_{k=1..n} cos(k*Pi/(2n+1))^(2n)`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = 2 ^ (2 * n) * ∑ k ∈ Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ (2 * n) := by
  have h1 := sum_cos_pow (2 * n + 1) n (by omega) (by omega)
  rw [sum_fold] at h1
  push_cast at h1
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  rw [a_eq n hn, h4]
  field_simp at h1
  linarith

/-- The sum of squares: `Sum_{k=1..n} cos(k*Pi/(2n+1))^2 = (2n-1)/4` for `n ≥ 1`. -/
theorem sum_cos_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ 2 = (2 * n - 1) / 4 := by
  have h1 := sum_cos_pow (2 * n + 1) 1 (by omega) (by omega)
  rw [sum_fold] at h1
  push_cast at h1
  norm_num at h1
  linarith

/-- The formula as printed in the entry, `2^(2n) * Sum_{k=1..n} cos(k*Pi/(2n+1))^2*n` with
`^2*n` read as `(cos(...)^2)*n`, holds only for `n = 1`. -/
theorem printed_form_iff (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = 2 ^ (2 * n) * ∑ k ∈ Icc 1 n, (Real.cos ((k : ℝ) * Real.pi / (2 * n + 1))) ^ 2 * n
      ↔ n = 1 := by
  rw [← sum_mul, sum_cos_sq n hn, a_eq n hn]
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4]
  constructor
  · intro h
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    have hC : ((2 * n).choose n : ℝ) < 4 ^ n := by
      have := Nat.centralBinom_lt_four_pow (n := n) (by omega)
      rw [Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    have h4pos : (0 : ℝ) < 4 ^ n := by positivity
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    -- from h: (2n+1) C - 4^n = 4^n (2n-1) n / 2
    have h' : (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) = 4 ^ n * (1 + (2 * n - 1) * n / 2) := by
      linarith
    by_cases hn3 : 3 ≤ n
    · have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hlt : (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) < (2 * n + 1) * 4 ^ n := by
        apply mul_lt_mul_of_pos_left hC; linarith
      have hge : (2 * (n : ℝ) + 1) ≤ 1 + (2 * n - 1) * n / 2 := by nlinarith
      nlinarith
    · have : n = 2 := by omega
      subst this
      norm_num [Nat.choose] at h'
  · rintro rfl
    norm_num [Nat.choose]

end A000531

#print axioms A000531.main
#print axioms A000531.printed_form_iff
