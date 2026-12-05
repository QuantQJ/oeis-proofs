/-
OEIS A190314 (offset 0): 0, 1, 5, 38, 390, 5049, 78960, ...
"The number of cycles in the digraph representation of all endofunctions on {1,2,...,n}."

Second conjecture of the entry (formula section):
  a(n) = e^n*Gamma(n) + n^n*( n*hypergeom([1,1],[2,n+2],n)/(n+1) - (-1)^n*Gamma(n)*Gamma(1-n,-n)
         + log(n) - polygamma(n) - 1/n + i*Pi )   for n > 0.

THIS FILE PROVES ONLY A PART OF THAT STATEMENT, namely the following identity between a finite sum
and convergent series, for every n >= 1 (theorem `main`):

  a(n) = n^n * ( e^n * Sum_{k=0..n-1} k!/n^(k+1)  -  Sum_{k>=1} n^k/(k*k!)  -  H(n)
                 +  Sum_{k>=1} n^k/(k*(n+1)_k) ),

where H(n) = 1 + 1/2 + ... + 1/n and (n+1)_k = (n+1)(n+2)...(n+k).  More generally the identity
F_n(x) = G_n(x) is proved for every real x > 0 (theorem `F_eq_G`).

What is NOT proved in Lean:
* the reduction of the conjectured closed form to the identity above.  It uses the upper
  incomplete Gamma function Gamma(1-n, -n) at a point of its branch cut (value taken as the limit
  from above), the exponential integral Ei, the hypergeometric function 2F2 and the digamma
  function; the incomplete Gamma function, Ei and 2F2 are not in Mathlib.
* the equality of the combinatorial definition (number of cycles) with the sum used below.

Definition used.  a(n) = Sum_{k=1..n} (k-1)!*binomial(n,k)*n^(n-k), a formula given in the entry
(G. Critzer), not the combinatorial definition of the name line.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A190314

open Finset Nat

/-- A190314 by the formula `a(n) = Sum_{k=1..n} (k-1)!*binomial(n,k)*n^(n-k)` of the entry. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, (k - 1)! * n.choose k * n ^ (n - k)

example : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 38 ∧ a 4 = 390 := by decide

/-- `F_n(x) = Sum_{k=1..n} binomial(n,k)*(k-1)!/x^k`. -/
noncomputable def F (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (n.choose (k + 1) : ℝ) * (k ! : ℝ) / x ^ (k + 1)

/-- The term `x^(k+1)*n!/((k+1)*(n+k+1)!) = x^(k+1)/((k+1)*(n+1)_(k+1))`. -/
noncomputable def p (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (k + 1) * (n ! : ℝ) / (((k : ℝ) + 1) * ((n + k + 1)! : ℝ))

/-- `P_n(x) = Sum_{k>=1} x^k/(k*(n+1)_k)`. -/
noncomputable def P (n : ℕ) (x : ℝ) : ℝ := ∑' k, p n x k

/-- `G_n(x) = e^x*Sum_{k<n} k!/x^(k+1) - Sum_{k>=1} x^k/(k*k!) - H(n) + Sum_{k>=1} x^k/(k*(n+1)_k)`. -/
noncomputable def G (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp x * ∑ k ∈ range n, (k ! : ℝ) / x ^ (k + 1) - P 0 x
    - ∑ k ∈ range n, 1 / ((k : ℝ) + 1) + P n x

theorem summable_shift (x : ℝ) : Summable (fun k : ℕ => x ^ (k + 1) / ((k + 1)! : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial x)

theorem p_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ p n x k := by
  unfold p
  positivity

theorem p_le (n : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) : p n x k ≤ x ^ (k + 1) / ((k + 1)! : ℝ) := by
  have h1 : n ! * (k + 1)! ≤ (n + k + 1)! :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n (k + 1))
  have h1R : (n ! : ℝ) * ((k + 1)! : ℝ) ≤ ((n + k + 1)! : ℝ) := by exact_mod_cast h1
  have hA : (0 : ℝ) < ((n + k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hxp : (0 : ℝ) < x ^ (k + 1) := pow_pos hx _
  unfold p
  rw [div_le_div_iff₀ (by positivity) hB]
  have h2 : (n ! : ℝ) * ((k + 1)! : ℝ) ≤ ((k : ℝ) + 1) * ((n + k + 1)! : ℝ) := by nlinarith
  calc x ^ (k + 1) * (n ! : ℝ) * ((k + 1)! : ℝ) = x ^ (k + 1) * ((n ! : ℝ) * ((k + 1)! : ℝ)) := by ring
    _ ≤ x ^ (k + 1) * (((k : ℝ) + 1) * ((n + k + 1)! : ℝ)) := mul_le_mul_of_nonneg_left h2 hxp.le

theorem summable_p (n : ℕ) {x : ℝ} (hx : 0 < x) : Summable (p n x) :=
  Summable.of_nonneg_of_le (p_nonneg n hx) (p_le n hx) (summable_shift x)

theorem p_succ_sub (n : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    p (n + 1) x k - p n x k
      = -((n ! : ℝ) / x ^ (n + 1) * (x ^ (k + (n + 2)) / ((k + (n + 2))! : ℝ))) := by
  have hA : ((n + 1 + k + 1)! : ℝ) = ((n : ℝ) + k + 2) * ((n + k + 1)! : ℝ) := by
    have e : n + 1 + k + 1 = (n + k + 1) + 1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  have hB : ((k + (n + 2))! : ℝ) = ((n : ℝ) + k + 2) * ((n + k + 1)! : ℝ) := by
    have e : k + (n + 2) = (n + k + 1) + 1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  have hC : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hx0 : x ≠ 0 := hx.ne'
  have hD : ((n + k + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hnk : ((n : ℝ) + k + 2) ≠ 0 := by positivity
  have hpow : x ^ (k + (n + 2)) = x ^ (k + 1) * x ^ (n + 1) := by ring
  unfold p
  rw [hA, hB, hC, hpow]
  generalize ((n + k + 1)! : ℝ) = D at *
  generalize (n ! : ℝ) = N at *
  field_simp
  ring

theorem P_succ_sub (n : ℕ) {x : ℝ} (hx : 0 < x) :
    P (n + 1) x - P n x
      = -((n ! : ℝ) / x ^ (n + 1) * ∑' k : ℕ, x ^ (k + (n + 2)) / ((k + (n + 2))! : ℝ)) := by
  unfold P
  rw [← (summable_p (n + 1) hx).tsum_sub (summable_p n hx), ← tsum_mul_left, ← tsum_neg]
  exact tsum_congr (p_succ_sub n hx)

theorem F_succ_sub (n : ℕ) {x : ℝ} (hx : 0 < x) :
    F (n + 1) x - F n x = (n ! : ℝ) / x ^ (n + 1) * ∑ i ∈ range (n + 1), x ^ i / (i ! : ℝ) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hFn : F n x = ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * (k ! : ℝ) / x ^ (k + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self]
    simp [F]
  rw [hFn]
  unfold F
  rw [← sum_sub_distrib, mul_sum, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hk)
  have hch : (((k + m).choose k : ℕ) : ℝ) * (k ! : ℝ) * (m ! : ℝ) = ((k + m)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have e : k + m + 1 - 1 - k = m := by omega
  have hm : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hpow : x ^ (k + m + 1) = x ^ (k + 1) * x ^ m := by ring
  have hsymm : (k + m).choose m = (k + m).choose k := Nat.choose_symm_add.symm
  rw [e, ← hch, Nat.choose_succ_succ', hpow]
  push_cast
  field_simp
  rw [hsymm]
  ring

theorem G_succ_sub (n : ℕ) {x : ℝ} (hx : 0 < x) :
    G (n + 1) x - G n x = (n ! : ℝ) / x ^ (n + 1) * ∑ i ∈ range (n + 1), x ^ i / (i ! : ℝ) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hexp : Real.exp x = ∑' j : ℕ, x ^ j / (j ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq.symm
  have hsplit := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add (n + 2)
  have hP := P_succ_sub n hx
  have hC : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hN : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hlast : (n ! : ℝ) / x ^ (n + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) = 1 / ((n : ℝ) + 1) := by
    rw [hC]
    field_simp
  unfold G
  rw [sum_range_succ, sum_range_succ, hexp, ← hsplit, sum_range_succ (fun i => x ^ i / (i ! : ℝ))]
  generalize (∑' k : ℕ, x ^ (k + (n + 2)) / ((k + (n + 2))! : ℝ)) = T at *
  generalize (∑ i ∈ range (n + 1), x ^ i / (i ! : ℝ)) = S at *
  generalize (∑ k ∈ range n, (k ! : ℝ) / x ^ (k + 1)) = A at *
  generalize (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) = H at *
  have hP' : P (n + 1) x = P n x - (n ! : ℝ) / x ^ (n + 1) * T := by linarith
  rw [hP']
  have key : (S + x ^ (n + 1) / ((n + 1)! : ℝ) + T) * (A + (n ! : ℝ) / x ^ (n + 1))
      = (S + x ^ (n + 1) / ((n + 1)! : ℝ) + T) * A + (n ! : ℝ) / x ^ (n + 1) * S
        + (n ! : ℝ) / x ^ (n + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) + (n ! : ℝ) / x ^ (n + 1) * T := by
    ring
  rw [key, hlast]
  ring

/-- `F_n(x) = G_n(x)` for every real `x > 0`. -/
theorem F_eq_G (n : ℕ) {x : ℝ} (hx : 0 < x) : F n x = G n x := by
  induction n with
  | zero => simp [F, G]
  | succ n ih =>
    have h1 := F_succ_sub n hx
    have h2 := G_succ_sub n hx
    linarith

theorem a_eq_F (n : ℕ) : (a n : ℝ) = (n : ℝ) ^ n * F n n := by
  have ha : a n = ∑ k ∈ range n, k ! * n.choose (k + 1) * n ^ (n - (k + 1)) := by
    unfold a
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    apply sum_congr (by simp)
    intro k _
    have e1 : 1 + k - 1 = k := by omega
    have e2 : 1 + k = k + 1 := by omega
    rw [e1, e2]
  rw [ha]
  unfold F
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have e : k + m + 1 - (k + 1) = m := by omega
  rw [e]
  have hN : (((k + m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  generalize (((k + m + 1 : ℕ) : ℝ)) = N at *
  generalize ((((k + m + 1).choose (k + 1) : ℕ)) : ℝ) = C
  have hpow : N ^ (k + m + 1) = N ^ m * N ^ (k + 1) := by ring
  rw [hpow]
  field_simp

theorem P_zero (x : ℝ) :
    P 0 x = ∑' k : ℕ, x ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1)! : ℝ)) := by
  unfold P
  apply tsum_congr
  intro k
  simp [p]

theorem P_asc (n : ℕ) (x : ℝ) :
    P n x = ∑' k : ℕ, x ^ (k + 1) / (((k : ℝ) + 1) * ((n + 1).ascFactorial (k + 1) : ℝ)) := by
  unfold P
  apply tsum_congr
  intro k
  have h : (n ! : ℝ) * ((n + 1).ascFactorial (k + 1) : ℝ) = ((n + k + 1)! : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial n (k + 1)
  have hN : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hasc : ((n + 1).ascFactorial (k + 1) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact (by exact_mod_cast Nat.factorial_ne_zero (n + k + 1) : ((n + k + 1)! : ℝ) ≠ 0) h.symm
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  unfold p
  rw [← h]
  field_simp

/-- **Main theorem (the part of the second conjecture proved here).** For `n ≥ 1`,
`a(n) = n^n*(e^n*Sum_{k<n} k!/n^(k+1) - Sum_{k>=1} n^k/(k*k!) - H(n) + Sum_{k>=1} n^k/(k*(n+1)_k))`,
the two series being indexed here by `k+1`, `k = 0, 1, 2, ...`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = (n : ℝ) ^ n *
      (Real.exp n * ∑ k ∈ range n, (k ! : ℝ) / (n : ℝ) ^ (k + 1)
        - ∑' k : ℕ, (n : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1)! : ℝ))
        - ∑ k ∈ range n, 1 / ((k : ℝ) + 1)
        + ∑' k : ℕ, (n : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((n + 1).ascFactorial (k + 1) : ℝ))) := by
  have hx : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [a_eq_F, F_eq_G n hx, G, P_zero, P_asc]

end A190314

#print axioms A190314.main
#print axioms A190314.F_eq_G
