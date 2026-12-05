/-
OEIS A164661 (offset 0): denominators of the definite integral of the Chebyshev polynomials
of the first kind, Integral_{x=0..1} T(n,x) dx (written in lowest terms).

Statement: for N >= 1 let M = 2*floor(N/2) + 1.  Then
  lcm(a(0), ..., a(N)) = 2*lcm(1, 3, ..., M).

Proved here:
* `A164661.integral_T`: Integral_{x=0..1} T(n,x) dx = R(n), where R(0) = 1, R(1) = 1/2,
  R(n) = -1/((n-1)(n+1)) for even n >= 2, R(n) = 1/(n+1) for n == 1 (mod 4) and
  R(n) = -1/(n-1) for n == 3 (mod 4);
* `A164661.den_eq`: hence a(n) = 1 for n = 0, (n-1)(n+1) for even n >= 2, n+1 for
  n == 1 (mod 4), n-1 for n == 3 (mod 4);
* `A164661.lcm_denominators`: the statement, for the denominators of the rational values
  of the integrals.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

open Polynomial Polynomial.Chebyshev

namespace A164661

/-- `t m = T_m(0)`. -/
noncomputable def t (m : ℕ) : ℝ := (T ℝ (m : ℤ)).eval 0

theorem t_step (m : ℕ) : t (m + 2) = -t m := by
  unfold t
  push_cast
  rw [T_add_two]
  simp

theorem t_eq_aux (m : ℕ) :
    (t m = if m % 2 = 1 then 0 else if m % 4 = 0 then 1 else -1) ∧
    (t (m + 1) = if (m + 1) % 2 = 1 then 0 else if (m + 1) % 4 = 0 then 1 else -1) := by
  induction m with
  | zero => simp [t]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [t_step, ih.1]
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem t_odd (m : ℕ) (h : m % 2 = 1) : t m = 0 := by
  rw [(t_eq_aux m).1, if_pos h]

theorem t_zero_mod (m : ℕ) (h : m % 4 = 0) : t m = 1 := by
  rw [(t_eq_aux m).1, if_neg (by omega), if_pos h]

theorem t_two_mod (m : ℕ) (h : m % 4 = 2) : t m = -1 := by
  rw [(t_eq_aux m).1, if_neg (by omega), if_neg (by omega)]

/-- The integral of `T_(k+2)` over `[0,1]`. -/
theorem integral_formula (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (T ℝ ((k + 2 : ℕ) : ℤ)).eval x =
      (1 - t (k + 3)) / (((k : ℝ) + 3) * 2) - (1 - t (k + 1)) / (((k : ℝ) + 1) * 2) := by
  have h3ne : (k : ℝ) + 3 ≠ 0 := by positivity
  have h1ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have key : ∫ x in (0 : ℝ)..1, (T ℝ ((k + 2 : ℕ) : ℤ)).eval x =
      ((T ℝ ((k : ℤ) + 3)).eval 1 / (((k : ℝ) + 3) * 2)
        - (T ℝ ((k : ℤ) + 1)).eval 1 / (((k : ℝ) + 1) * 2))
      - ((T ℝ ((k : ℤ) + 3)).eval 0 / (((k : ℝ) + 3) * 2)
        - (T ℝ ((k : ℤ) + 1)).eval 0 / (((k : ℝ) + 1) * 2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (T ℝ ((k : ℤ) + 3)).eval x / (((k : ℝ) + 3) * 2)
        - (T ℝ ((k : ℤ) + 1)).eval x / (((k : ℝ) + 1) * 2))
    · intro x _
      have h3 := (T ℝ ((k : ℤ) + 3)).hasDerivAt x
      have h1 := (T ℝ ((k : ℤ) + 1)).hasDerivAt x
      have h := (h3.div_const (((k : ℝ) + 3) * 2)).sub (h1.div_const (((k : ℝ) + 1) * 2))
      convert h using 1
      have hU := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U ℝ (k : ℤ))
      rw [eval_mul, eval_sub] at hU
      have h2 : (Polynomial.eval x (2 : ℝ[X])) = 2 := by simp
      rw [h2] at hU
      have d3 : eval x (derivative (T ℝ ((k : ℤ) + 3))) =
          ((k : ℝ) + 3) * eval x (U ℝ ((k : ℤ) + 2)) := by
        rw [T_derivative_eq_U, eval_mul, eval_intCast]
        have e : (k : ℤ) + 3 - 1 = (k : ℤ) + 2 := by ring
        rw [e]; push_cast; ring
      have d1 : eval x (derivative (T ℝ ((k : ℤ) + 1))) =
          ((k : ℝ) + 1) * eval x (U ℝ (k : ℤ)) := by
        rw [T_derivative_eq_U, eval_mul, eval_intCast]
        have e : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [e]; push_cast; ring
      rw [d3, d1, mul_div_mul_left _ _ h3ne, mul_div_mul_left _ _ h1ne]
      push_cast
      linarith
    · exact (Polynomial.continuous _).intervalIntegrable _ _
  rw [key, T_eval_one, T_eval_one]
  have e3 : (T ℝ ((k : ℤ) + 3)).eval 0 = t (k + 3) := by unfold t; push_cast; rfl
  have e1 : (T ℝ ((k : ℤ) + 1)).eval 0 = t (k + 1) := by unfold t; push_cast; rfl
  rw [e3, e1]
  ring

/-- The closed form of the denominators. -/
def A (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n % 2 = 0 then (n - 1) * (n + 1) else if n % 4 = 1 then n + 1 else n - 1

/-- The closed form of the integrals. -/
def R (n : ℕ) : ℚ := (if n = 0 ∨ n % 4 = 1 then 1 else -1) / (A n : ℚ)

theorem A_pos (n : ℕ) : 0 < A n := by
  unfold A
  split_ifs with h0 h2 h4
  · norm_num
  · exact Nat.mul_pos (by omega) (by omega)
  · omega
  · omega

theorem R_den (n : ℕ) : (R n).den = A n := by
  unfold R
  split_ifs
  · rw [one_div]; exact Rat.inv_natCast_den_of_pos (A_pos n)
  · rw [neg_div, one_div, Rat.den_neg_eq_den]; exact Rat.inv_natCast_den_of_pos (A_pos n)

/-- `Integral_{x=0..1} T_n(x) dx = R(n)`. -/
theorem integral_T (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (T ℝ (n : ℤ)).eval x = (R n : ℝ) := by
  rcases n with _ | _ | k
  · simp [R, A]
  · simp [R, A]
  · rw [integral_formula]
    obtain ⟨j, rfl | rfl | rfl | rfl⟩ :
        ∃ j, k = 4 * j ∨ k = 4 * j + 1 ∨ k = 4 * j + 2 ∨ k = 4 * j + 3 := ⟨k / 4, by omega⟩
    · rw [t_odd _ (by omega), t_odd _ (by omega)]
      have hA : A (4 * j + 1 + 1) = (4 * j + 1) * (4 * j + 3) := by
        unfold A; rw [if_neg (by omega), if_pos (by omega)]
        congr 1
      have hR : R (4 * j + 1 + 1) = -1 / (((4 * j + 1) * (4 * j + 3) : ℕ) : ℚ) := by
        unfold R; rw [if_neg (by omega), hA]
      rw [hR]; push_cast; field_simp; ring
    · rw [t_zero_mod _ (by omega), t_two_mod _ (by omega)]
      have hA : A (4 * j + 1 + 1 + 1) = 4 * j + 2 := by
        unfold A; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        omega
      have hR : R (4 * j + 1 + 1 + 1) = -1 / ((4 * j + 2 : ℕ) : ℚ) := by
        unfold R; rw [if_neg (by omega), hA]
      rw [hR]; push_cast; field_simp; ring
    · rw [t_odd _ (by omega), t_odd _ (by omega)]
      have hA : A (4 * j + 2 + 1 + 1) = (4 * j + 3) * (4 * j + 5) := by
        unfold A; rw [if_neg (by omega), if_pos (by omega)]
        congr 1
      have hR : R (4 * j + 2 + 1 + 1) = -1 / (((4 * j + 3) * (4 * j + 5) : ℕ) : ℚ) := by
        unfold R; rw [if_neg (by omega), hA]
      rw [hR]; push_cast; field_simp; ring
    · rw [t_two_mod _ (by omega), t_zero_mod _ (by omega)]
      have hA : A (4 * j + 3 + 1 + 1) = 4 * j + 6 := by
        unfold A; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hR : R (4 * j + 3 + 1 + 1) = 1 / ((4 * j + 6 : ℕ) : ℚ) := by
        unfold R; rw [if_pos (by omega), hA]
      rw [hR]; push_cast; field_simp; ring

/-- If `r n` is the rational value of the integral, its denominator is `A n`. -/
theorem den_eq (r : ℕ → ℚ)
    (hr : ∀ n, (r n : ℝ) = ∫ x in (0 : ℝ)..1, (T ℝ (n : ℤ)).eval x) (n : ℕ) :
    (r n).den = A n := by
  have : r n = R n := by
    have h := (hr n).trans (integral_T n)
    exact_mod_cast h
  rw [this, R_den]

/-! ### the least common multiple -/

theorem coprime_two_lcm_odd (K : ℕ) :
    Nat.Coprime 2 ((Finset.range K).lcm (fun i => 2 * i + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.lcm_insert]
    have h1 : Nat.Coprime 2 (2 * K + 1) := Nat.coprime_two_left.mpr ⟨K, rfl⟩
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right h1 ih)

theorem odd_dvd_lcm (K i : ℕ) (hi : i < K) :
    2 * i + 1 ∣ (Finset.range K).lcm (fun i => 2 * i + 1) :=
  Finset.dvd_lcm (f := fun i => 2 * i + 1) (Finset.mem_range.mpr hi)

theorem lcm_A (N : ℕ) (hN : 1 ≤ N) :
    (Finset.range (N + 1)).lcm A = 2 * (Finset.range (N / 2 + 1)).lcm (fun i => 2 * i + 1) := by
  set L := (Finset.range (N / 2 + 1)).lcm (fun i => 2 * i + 1) with hL
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro n hn
    have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
    by_cases h0 : n = 0
    · subst h0; simp [A]
    by_cases h2 : n % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 1) := ⟨n / 2 - 1, by omega⟩
      have hA : A (2 * (j + 1)) = (2 * j + 1) * (2 * (j + 1) + 1) := by
        unfold A; rw [if_neg (by omega), if_pos (by omega)]
        congr 1
      rw [hA]
      have d1 : 2 * j + 1 ∣ L := odd_dvd_lcm _ j (by omega)
      have d2 : 2 * (j + 1) + 1 ∣ L := odd_dvd_lcm _ (j + 1) (by omega)
      have hc : Nat.Coprime (2 * j + 1) (2 * (j + 1) + 1) := by
        have : 2 * (j + 1) + 1 = 2 + (2 * j + 1) := by ring
        rw [this, Nat.coprime_add_self_right]
        exact Nat.coprime_two_right.mpr ⟨j, rfl⟩
      exact Dvd.dvd.mul_left (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc d1 d2) 2
    · have hodd : ∃ j, (n = 4 * j + 1 ∨ n = 4 * j + 3) := ⟨n / 4, by omega⟩
      obtain ⟨j, rfl | rfl⟩ := hodd
      · have hA : A (4 * j + 1) = 2 * (2 * j + 1) := by
          unfold A; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          ring
        rw [hA]
        exact mul_dvd_mul_left 2 (odd_dvd_lcm _ j (by omega))
      · have hA : A (4 * j + 3) = 2 * (2 * j + 1) := by
          unfold A; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega
        rw [hA]
        exact mul_dvd_mul_left 2 (odd_dvd_lcm _ j (by omega))
  · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_two_lcm_odd _)
    · have hA1 : A 1 = 2 := by decide
      rw [← hA1]
      exact Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
    · apply Finset.lcm_dvd
      intro i hi
      have hi' : i ≤ N / 2 := by have := Finset.mem_range.mp hi; omega
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hA : A (2 * (j + 1)) = (2 * j + 1) * (2 * (j + 1) + 1) := by
          unfold A; rw [if_neg (by omega), if_pos (by omega)]
          congr 1
        have hd : A (2 * (j + 1)) ∣ (Finset.range (N + 1)).lcm A :=
          Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
        exact dvd_trans (hA ▸ Dvd.intro_left _ rfl) hd

/-- A164661: if `a(n)` is the denominator of `Integral_{x=0..1} T_n(x) dx`, then for `N ≥ 1`
`lcm(a(0), ..., a(N)) = 2 * lcm(1, 3, ..., 2*floor(N/2)+1)`. -/
theorem lcm_denominators (r : ℕ → ℚ)
    (hr : ∀ n, (r n : ℝ) = ∫ x in (0 : ℝ)..1, (T ℝ (n : ℤ)).eval x) (N : ℕ) (hN : 1 ≤ N) :
    (Finset.range (N + 1)).lcm (fun n => (r n).den) =
      2 * (Finset.range (N / 2 + 1)).lcm (fun i => 2 * i + 1) := by
  have : (fun n => (r n).den) = A := funext (den_eq r hr)
  rw [this]
  exact lcm_A N hN

end A164661

#print axioms A164661.integral_T
#print axioms A164661.den_eq
#print axioms A164661.lcm_denominators
