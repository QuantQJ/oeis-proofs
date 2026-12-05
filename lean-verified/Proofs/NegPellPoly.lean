/-
Shared lemmas for OEIS A399755 (the polynomials P_j, j odd).

`P i u` is P_(2i+1)(u), defined by P_1(u) = u, P_3(u) = 4u^3 + 3u,
P_(j+4)(u) = (4u^2 + 2)*P_(j+2)(u) - P_j(u).  Results: P_(2i+1)(u) = sinh((2i+1)*arsinh(u))
(`P_eq_sinh`); if z = x + y*sqrt(d) has norm -1 then the rational part of z^(2i+1) is
P_(2i+1)(x) (`re_pow_odd`); the squarefree part of a positive integer is unique
(`sqfree_unique`).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.NegPell

namespace NegPell

open Zsqrtd

variable {d : ℤ}

/-- P i u = P_(2i+1)(u). -/
def P : ℕ → ℤ → ℤ
  | 0, u => u
  | 1, u => 4 * u ^ 3 + 3 * u
  | (i + 2), u => (4 * u ^ 2 + 2) * P (i + 1) u - P i u

theorem P_zero (u : ℤ) : P 0 u = u := by rw [P]

theorem P_one (u : ℤ) : P 1 u = 4 * u ^ 3 + 3 * u := by rw [P]

theorem P_add_two (i : ℕ) (u : ℤ) :
    P (i + 2) u = (4 * u ^ 2 + 2) * P (i + 1) u - P i u := by rw [P]

theorem pow_four_eq {z : ℤ√d} (hz : z.norm = -1) :
    z ^ 4 = (⟨4 * z.re ^ 2 + 2, 0⟩ : ℤ√d) * z ^ 2 - 1 := by
  have E := norm_eq hz
  have e4 : z ^ 4 = z * z * (z * z) := by ring
  have e2 : z ^ 2 = z * z := by ring
  rw [e4, e2]
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.re_one]
    linear_combination (-(d * z.im ^ 2 + 3 * z.re ^ 2 - 1)) * E
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_sub, Zsqrtd.im_one]
    linear_combination (-(4 * z.re * z.im)) * E

theorem pow_add_four {z : ℤ√d} (hz : z.norm = -1) (n : ℕ) :
    (z ^ (n + 4)).re = (4 * z.re ^ 2 + 2) * (z ^ (n + 2)).re - (z ^ n).re := by
  have h4 : z ^ (n + 4) = z ^ n * z ^ 4 := by ring
  have h : z ^ (n + 4) = (⟨4 * z.re ^ 2 + 2, 0⟩ : ℤ√d) * z ^ (n + 2) - z ^ n := by
    rw [h4, pow_four_eq hz]; ring
  rw [h, Zsqrtd.re_sub, Zsqrtd.re_mul]
  show (4 * z.re ^ 2 + 2) * (z ^ (n + 2)).re + d * 0 * (z ^ (n + 2)).im - (z ^ n).re = _
  ring

/-- The rational part of z^(2i+1) is P_(2i+1)(re z) when z has norm -1. -/
theorem re_pow_odd {z : ℤ√d} (hz : z.norm = -1) (i : ℕ) :
    (z ^ (2 * i + 1)).re = P i z.re := by
  have key : ∀ i, (z ^ (2 * i + 1)).re = P i z.re
      ∧ (z ^ (2 * (i + 1) + 1)).re = P (i + 1) z.re := by
    intro i
    induction i with
    | zero =>
      refine ⟨by simp [P_zero], ?_⟩
      show (z ^ 3).re = P 1 z.re
      rw [re_cube hz, P_one]
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      show (z ^ (2 * i + 1 + 4)).re = P (i + 2) z.re
      rw [pow_add_four hz, P_add_two, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, ih.1, ih.2]
  exact (key i).1

/-- P_(2i+1)(u) = sinh((2i+1)*arsinh(u)). -/
theorem P_eq_sinh (i : ℕ) (u : ℤ) :
    (P i u : ℝ) = Real.sinh (((2 * i + 1 : ℕ) : ℝ) * Real.arsinh u) := by
  have hu := Real.sinh_arsinh (u : ℝ)
  generalize Real.arsinh (u : ℝ) = a at hu ⊢
  have key : ∀ i : ℕ, ((P i u : ℤ) : ℝ) = Real.sinh (((2 * i + 1 : ℕ) : ℝ) * a)
      ∧ ((P (i + 1) u : ℤ) : ℝ) = Real.sinh (((2 * (i + 1) + 1 : ℕ) : ℝ) * a) := by
    intro i
    induction i with
    | zero =>
      refine ⟨by rw [P_zero]; simp [hu], ?_⟩
      show ((P 1 u : ℤ) : ℝ) = Real.sinh (((3 : ℕ) : ℝ) * a)
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.sinh_three_mul, hu, P_one]
      push_cast; ring
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      show ((P (i + 2) u : ℤ) : ℝ) = Real.sinh (((2 * (i + 2) + 1 : ℕ) : ℝ) * a)
      have e1 : ((2 * (i + 2) + 1 : ℕ) : ℝ) * a = ((2 * (i + 1) + 1 : ℕ) : ℝ) * a + 2 * a := by
        push_cast; ring
      have e0 : ((2 * i + 1 : ℕ) : ℝ) * a = ((2 * (i + 1) + 1 : ℕ) : ℝ) * a - 2 * a := by
        push_cast; ring
      rw [e1, P_add_two, Int.cast_sub, Int.cast_mul, ih.1, ih.2, e0]
      generalize ((2 * (i + 1) + 1 : ℕ) : ℝ) * a = x
      rw [Real.sinh_add, Real.sinh_sub, Real.cosh_two_mul, Real.cosh_sq a, hu]
      push_cast; ring
  exact (key i).1

/-- If a*q^2 = d*p^2 with a, d squarefree and p, q > 0, then a = d. -/
theorem sqfree_unique {a d p q : ℕ} (ha : Squarefree a) (hd : Squarefree d) (hp : 0 < p)
    (hq : 0 < q) (h : a * q ^ 2 = d * p ^ 2) : a = d := by
  obtain ⟨g, p', q', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
  have h' : a * q' ^ 2 = d * p' ^ 2 := by
    have h2 : g ^ 2 * (a * q' ^ 2) = g ^ 2 * (d * p' ^ 2) := by linear_combination h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg 2) h2
  have hp1 : p' = 1 := by
    have h3 : p' ^ 2 ∣ a * q' ^ 2 := ⟨d, by rw [h']; ring⟩
    have h4 : p' ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_right h3
    exact Nat.isUnit_iff.mp (ha p' (by rwa [pow_two] at h4))
  have hq1 : q' = 1 := by
    have h3 : q' ^ 2 ∣ d * p' ^ 2 := ⟨a, by rw [← h']; ring⟩
    have h4 : q' ^ 2 ∣ d := (Nat.Coprime.pow 2 2 hcop.symm).dvd_of_dvd_mul_right h3
    exact Nat.isUnit_iff.mp (hd q' (by rwa [pow_two] at h4))
  rw [hp1, hq1] at h'
  simpa using h'

end NegPell
