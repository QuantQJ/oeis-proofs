/-
OEIS A057081: "Even-indexed Chebyshev U-polynomials evaluated at sqrt(11)/2."
Offset 0; a(n) = 9*a(n-1) - a(n-2), a(0) = 1, a(1) = 10 (formula and program lines
of the entry).

Statement proved here.  Let s(k) = a(0) + a(1) + ... + a(k-1).  For all integers
r >= 0, k >= 0 and N >= 0,

  Sum_{n=1..N} (-1)^(n+1) * a(r+k*n) / (a(r+k*n)^2 - s(k))
     = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1))),

and for k >= 1 the infinite alternating sum converges to 1/(a(r) + a(r+k)).
(The summand a/(a^2 - s) is the entry's 1/(a - s/a).)  For r = 0 the limit is
1/(1 + a(k)), the value in the conjecture of Peter Bala (Jun 08 2025) in the entry.

Also proved: `a` as defined here by the recurrence is the sequence of the name line,
a(n) = U_{2n}(sqrt(11)/2) with Mathlib's Chebyshev polynomials of the second kind; and
7*a(n)^2 - 11*A070998(n)^2 = -4, where A070998 is "a(n) = 9*a(n-1) - a(n-2) for
n > 0, a(0)=1, a(-1)=1" (so A070998(1) = 8).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A057081

/-- A057081: a(0) = 1, a(1) = 10, a(n) = 9*a(n-1) - a(n-2). -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | n + 2 => 9 * a (n + 1) - a n

/-- s(k) = a(0) + a(1) + ... + a(k-1). -/
def s (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a i

/-- Auxiliary: u(0) = 0, u(1) = 1, u(n) = 9*u(n-1) - u(n-2). -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 9 * u (n + 1) - u n

/-- Auxiliary: t(k) = u(k+1) - u(k-1), written as 2*u(k+1) - 9*u(k). -/
def t (k : ℕ) : ℤ := 2 * u (k + 1) - 9 * u k

theorem a_add_two (n : ℕ) : a (n + 2) = 9 * a (n + 1) - a n := by
  rw [a]

theorem u_add_two (n : ℕ) : u (n + 2) = 9 * u (n + 1) - u n := by
  rw [u]

/-- a(n) >= 1 and a(n+1) >= a(n) + 1. -/
theorem a_growth (n : ℕ) : 1 ≤ a n ∧ a n + 1 ≤ a (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨by linarith [ih.1, ih.2], ?_⟩
    rw [a_add_two]
    linarith [ih.1, ih.2]

theorem a_pos (n : ℕ) : 0 < a n := by linarith [(a_growth n).1]

/-- a(n) >= n + 1. -/
theorem a_ge (n : ℕ) : (n : ℤ) + 1 ≤ a n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := (a_growth n).2
    push_cast
    linarith

/-- a(n)^2 - 9*a(n)*a(n+1) + a(n+1)^2 = 11. -/
theorem a_invariant (n : ℕ) : a n ^ 2 - 9 * a n * a (n + 1) + a (n + 1) ^ 2 = 11 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a_add_two]
    linear_combination ih

/-- u(k+1)^2 - 9*u(k)*u(k+1) + u(k)^2 = 1. -/
theorem u_invariant (k : ℕ) : u (k + 1) ^ 2 - 9 * u k * u (k + 1) + u k ^ 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [u_add_two]
    linear_combination ih

/-- Addition formula: a(i+k) = u(k)*a(i+1) - (9*u(k) - u(k+1))*a(i). -/
theorem a_add (i : ℕ) : ∀ k : ℕ,
    a (i + k) = u k * a (i + 1) - (9 * u k - u (k + 1)) * a i ∧
    a (i + (k + 1)) = u (k + 1) * a (i + 1) - (9 * u (k + 1) - u (k + 2)) * a i := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [u]
    · simp [u]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : i + (k + 1 + 1) = (i + k) + 2 := by ring
    have e' : i + (k + 1) = i + k + 1 := by ring
    rw [e, a_add_two, ← e', ih.1, ih.2, u_add_two (k + 1), u_add_two k]
    ring

/-- a(k) = u(k+1) + u(k). -/
theorem a_eq_u (k : ℕ) : a k = u (k + 1) + u k := by
  have h := (a_add 0 k).1
  simp only [zero_add] at h
  rw [h]
  simp [a]
  ring

/-- 7*s(k) = t(k) - 2. -/
theorem seven_s (k : ℕ) : 7 * s k = t k - 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs : s (k + 1) = s k + a k := by
      simp [s, Finset.sum_range_succ]
    rw [hs, mul_add, ih, a_eq_u]
    simp only [t]
    rw [u_add_two]
    ring

/-- t(k)^2 - 77*u(k)^2 = 4. -/
theorem t_sq (k : ℕ) : t k ^ 2 - 77 * u k ^ 2 = 4 := by
  have h := u_invariant k
  simp only [t]
  linear_combination 4 * h

/-- t(k) >= 2. -/
theorem t_ge (k : ℕ) : 2 ≤ t k := by
  have h := seven_s k
  have hs : 0 ≤ s k := Finset.sum_nonneg fun i _ => (a_pos i).le
  linarith

/-- a(i+2k) = t(k)*a(i+k) - a(i). -/
theorem a_step (i k : ℕ) : a (i + 2 * k) = t k * a (i + k) - a i := by
  have h1 := (a_add i k).1
  have h2 := (a_add (i + 1) k).1
  have h3 := (a_add (i + k) k).1
  have e1 : i + k + k = i + 2 * k := by ring
  have e2 : i + 1 + k = i + k + 1 := by ring
  have e3 : i + 1 + 1 = i + 2 := by ring
  rw [e1] at h3
  rw [e2, e3, a_add_two] at h2
  have hu := u_invariant k
  rw [h3, h2, h1]
  simp only [t]
  linear_combination (-(a i)) * hu

/-- a(i)^2 - t(k)*a(i)*a(i+k) + a(i+k)^2 = 11*u(k)^2. -/
theorem a_quad (i k : ℕ) :
    a i ^ 2 - t k * a i * a (i + k) + a (i + k) ^ 2 = 11 * u k ^ 2 := by
  have h1 := (a_add i k).1
  have hu := u_invariant k
  have ha := a_invariant i
  rw [h1]
  simp only [t]
  linear_combination (u k ^ 2) * ha - (a i ^ 2) * hu

/-- (a(i) + a(i+k)) * (a(i+k) + a(i+2k)) = (t(k) + 2) * (a(i+k)^2 - s(k)). -/
theorem key_prod (i k : ℕ) :
    (a i + a (i + k)) * (a (i + k) + a (i + 2 * k))
      = (t k + 2) * (a (i + k) ^ 2 - s k) := by
  have h1 := a_step i k
  have h2 := a_quad i k
  have h3 := seven_s k
  have h4 := t_sq k
  rw [h1]
  have h7 : (7 : ℤ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h7
  linear_combination (-7 : ℤ) * h2 + h4 + (t k + 2) * h3

/-- (a(i) + a(i+k)) + (a(i+k) + a(i+2k)) = (t(k) + 2) * a(i+k). -/
theorem key_sum (i k : ℕ) :
    (a i + a (i + k)) + (a (i + k) + a (i + 2 * k)) = (t k + 2) * a (i + k) := by
  rw [a_step i k]; ring

/-- The denominator a(i+k)^2 - s(k) is positive. -/
theorem denom_pos (i k : ℕ) : 0 < a (i + k) ^ 2 - s k := by
  have h := key_prod i k
  have hp : 0 < (a i + a (i + k)) * (a (i + k) + a (i + 2 * k)) :=
    mul_pos (by linarith [a_pos i, a_pos (i + k)])
      (by linarith [a_pos (i + k), a_pos (i + 2 * k)])
  rw [h] at hp
  have ht : 0 < t k + 2 := by linarith [t_ge k]
  exact (pos_iff_pos_of_mul_pos hp).mp ht

/-- Each summand splits: a(j)/(a(j)^2 - s(k)) = 1/(a(j-k) + a(j)) + 1/(a(j) + a(j+k)),
written with j = i + k. -/
theorem term_split (i k : ℕ) :
    (a (i + k) : ℚ) / ((a (i + k) : ℚ) ^ 2 - s k)
      = 1 / ((a i : ℚ) + a (i + k)) + 1 / ((a (i + k) : ℚ) + a (i + 2 * k)) := by
  have hprod : ((a i : ℚ) + a (i + k)) * ((a (i + k) : ℚ) + a (i + 2 * k))
      = ((t k : ℚ) + 2) * ((a (i + k) : ℚ) ^ 2 - s k) := by
    exact_mod_cast key_prod i k
  have hsum : ((a i : ℚ) + a (i + k)) + ((a (i + k) : ℚ) + a (i + 2 * k))
      = ((t k : ℚ) + 2) * a (i + k) := by
    exact_mod_cast key_sum i k
  have hA : (0 : ℚ) < (a i : ℚ) + a (i + k) := by
    exact_mod_cast (by linarith [a_pos i, a_pos (i + k)] : 0 < a i + a (i + k))
  have hB : (0 : ℚ) < (a (i + k) : ℚ) + a (i + 2 * k) := by
    exact_mod_cast
      (by linarith [a_pos (i + k), a_pos (i + 2 * k)] : 0 < a (i + k) + a (i + 2 * k))
  have hD : (0 : ℚ) < (a (i + k) : ℚ) ^ 2 - s k := by
    exact_mod_cast denom_pos i k
  have hT : (0 : ℚ) < (t k : ℚ) + 2 := by
    exact_mod_cast (by linarith [t_ge k] : 0 < t k + 2)
  rw [div_add_div _ _ hA.ne' hB.ne', div_eq_div_iff hD.ne' (mul_pos hA hB).ne']
  rw [hprod]
  have e : (1 * ((a (i + k) : ℚ) + a (i + 2 * k)) + ((a i : ℚ) + a (i + k)) * 1)
      = ((t k : ℚ) + 2) * a (i + k) := by
    rw [← hsum]; ring
  rw [e]; ring

/-- Main theorem (finite identity).  For all r, k, N >= 0:
Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
  = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1))). -/
theorem finite_sum (r k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k))
      = 1 / ((a r : ℚ) + a (r + k))
        + (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h := term_split (r + k * N) k
    have e1 : r + k * N + k = r + k * (N + 1) := by ring
    have e2 : r + k * N + 2 * k = r + k * (N + 1 + 1) := by ring
    rw [e1, e2] at h
    rw [h]
    ring

/-- The infinite alternating sum, for k >= 1:
Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) = 1/(a(r) + a(r+k)),
as the limit of the partial sums. -/
theorem infinite_sum (r k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k)))
      Filter.atTop (nhds (1 / ((a r : ℚ) + a (r + k)))) := by
  have hfun : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k)))
      = fun N : ℕ => 1 / ((a r : ℚ) + a (r + k))
        + (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) := by
    funext N
    exact finite_sum r k N
  rw [hfun]
  have hup : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℚ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow : Filter.Tendsto (fun N : ℕ => -(1 / ((N : ℚ) + 1))) Filter.atTop (nhds 0) := by
    simpa using hup.neg
  have hbound : ∀ N : ℕ,
      -(1 / ((N : ℚ) + 1))
          ≤ (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) ∧
        (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1)))
          ≤ 1 / ((N : ℚ) + 1) := by
    intro N
    have hge : (N : ℤ) + 1 ≤ a (r + k * N) + a (r + k * (N + 1)) := by
      have h1 := a_ge (r + k * N)
      have h2 := a_pos (r + k * (N + 1))
      have h3 : (N : ℤ) ≤ ((r + k * N : ℕ) : ℤ) := by
        have : N ≤ r + k * N := by nlinarith
        exact_mod_cast this
      linarith
    have hgeq : (N : ℚ) + 1 ≤ (a (r + k * N) : ℚ) + a (r + k * (N + 1)) := by
      exact_mod_cast hge
    have hNpos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
    have hDpos : (0 : ℚ) < (a (r + k * N) : ℚ) + a (r + k * (N + 1)) :=
      lt_of_lt_of_le hNpos hgeq
    have h1 : 1 / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) ≤ 1 / ((N : ℚ) + 1) :=
      one_div_le_one_div_of_le hNpos hgeq
    have h2 : 0 < 1 / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) :=
      one_div_pos.mpr hDpos
    have h3 : 0 < 1 / ((N : ℚ) + 1) := one_div_pos.mpr hNpos
    rcases neg_one_pow_eq_or ℚ (N + 1) with h | h
    · rw [h]
      exact ⟨by linarith, h1⟩
    · rw [h, neg_div]
      exact ⟨by linarith, by linarith⟩
  have hzero : Filter.Tendsto
      (fun N : ℕ => (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
      (fun N => (hbound N).1) (fun N => (hbound N).2)
  simpa using hzero.const_add (1 / ((a r : ℚ) + a (r + k)))

/-- The case r = 0 (the form of the conjecture in the entry), k >= 1:
Sum_{n>=1} (-1)^(n+1)/(a(k*n) - s(k)/a(k*n)) = 1/(1 + a(k)). -/
theorem bala (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) / ((a (k * n) : ℚ) - s k / a (k * n)))
      Filter.atTop (nhds (1 / (1 + (a k : ℚ)))) := by
  have h := infinite_sum 0 k hk
  simp only [zero_add] at h
  have e : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) / ((a (k * n) : ℚ) - s k / a (k * n)))
      = fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (k * n) : ℚ) / ((a (k * n) : ℚ) ^ 2 - s k)) := by
    funext N
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hne : (a (k * n) : ℚ) ≠ 0 := by exact_mod_cast (a_pos (k * n)).ne'
    have hD : (a (k * n) : ℚ) ^ 2 - s k ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i, k * n = i + k :=
        ⟨k * n - k, by
          have : k ≤ k * n := Nat.le_mul_of_pos_right k hn1
          omega⟩
      rw [hi]
      exact_mod_cast (denom_pos i k).ne'
    have hsub : (a (k * n) : ℚ) - s k / a (k * n)
        = ((a (k * n) : ℚ) ^ 2 - s k) / a (k * n) := by
      field_simp
    rw [hsub, div_div_eq_mul_div, mul_div_assoc]
  rw [e]
  simpa [a] using h

/-- The sequence defined by the recurrence is the sequence of the name line:
a(n) = U_{2n}(sqrt(11)/2). -/
theorem a_eq_chebyshev (n : ℕ) :
    (a n : ℝ) = (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval (Real.sqrt 11 / 2) := by
  have hsq : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hrec : ∀ m : ℤ,
      (Polynomial.Chebyshev.U ℝ (m + 2)).eval (Real.sqrt 11 / 2)
        = Real.sqrt 11 * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (Real.sqrt 11 / 2)
          - (Polynomial.Chebyshev.U ℝ m).eval (Real.sqrt 11 / 2) := by
    intro m
    rw [Polynomial.Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    ring
  have h : ∀ n : ℕ,
      (a n : ℝ) = (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval (Real.sqrt 11 / 2) ∧
      (a n : ℝ) + a (n + 1) = Real.sqrt 11
        * (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1)).eval (Real.sqrt 11 / 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [a], ?_⟩
      simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.Chebyshev.U_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      simp only [a]
      push_cast
      linear_combination (-1 : ℝ) * hsq
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have e1 : (2 * ((n + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 2 := by push_cast; ring
      have e2 : (2 * ((n + 1 : ℕ) : ℤ)) + 1 = (2 * (n : ℤ) + 1) + 2 := by push_cast; ring
      have e3 : (2 * (n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 2 := by ring
      have r1 := hrec (2 * (n : ℤ))
      have r2 := hrec (2 * (n : ℤ) + 1)
      rw [e3] at r2
      have hc : (a (n + 1) : ℝ)
          = (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 2)).eval (Real.sqrt 11 / 2) := by
        rw [r1]; linarith
      refine ⟨by rw [e1]; exact hc, ?_⟩
      rw [e2, r2, ← hc, a_add_two]
      push_cast
      linear_combination (-(a (n + 1) : ℝ)) * hsq - h2
  exact (h n).1

/-- A070998: a(0) = 1, a(1) = 8, a(n) = 9*a(n-1) - a(n-2). -/
def A070998 : ℕ → ℤ
  | 0 => 1
  | 1 => 8
  | n + 2 => 9 * A070998 (n + 1) - A070998 n

/-- 7*a(n)^2 - 11*A070998(n)^2 = -4. -/
theorem seven_eleven (n : ℕ) : 7 * a n ^ 2 - 11 * A070998 n ^ 2 = -4 := by
  have h : ∀ n : ℕ, 7 * a n ^ 2 - 11 * A070998 n ^ 2 = -4 ∧
      7 * a n * a (n + 1) - 11 * A070998 n * A070998 (n + 1) = -18 ∧
      7 * a (n + 1) ^ 2 - 11 * A070998 (n + 1) ^ 2 = -4 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨h3, ?_, ?_⟩
      · rw [a_add_two, A070998]
        linear_combination 9 * h3 - h2
      · rw [a_add_two, A070998]
        linear_combination 81 * h3 - 18 * h2 + h1
  exact (h n).1

end A057081

#print axioms A057081.finite_sum
#print axioms A057081.infinite_sum
#print axioms A057081.bala
#print axioms A057081.a_eq_chebyshev
#print axioms A057081.seven_eleven
