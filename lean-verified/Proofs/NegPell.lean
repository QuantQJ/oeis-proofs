/-
Common theory for the OEIS entries A399491 and A399755: the negative Pell equation
x^2 - d*y^2 = -1 in the ring Z[sqrt d] (Mathlib's `ℤ√d`).

Main results: if eta is the least positive solution, then the positive solutions are exactly the
odd powers eta^(2k+1), k >= 0, and their rational parts increase strictly with k.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace NegPell

open Zsqrtd

variable {d : ℤ}

/-- `z = x + y sqrt d` with `x, y > 0` and `x^2 - d y^2 = -1`. -/
def PosSol (d : ℤ) (z : ℤ√d) : Prop := 0 < z.re ∧ 0 < z.im ∧ z.norm = -1

/-- The least positive solution of `x^2 - d y^2 = -1` (least `x`, equivalently least `y`). -/
def IsLeast (d : ℤ) (η : ℤ√d) : Prop := PosSol d η ∧ ∀ z, PosSol d z → η.re ≤ z.re

theorem norm_eq {z : ℤ√d} (h : z.norm = -1) : z.re ^ 2 - d * z.im ^ 2 = -1 := by
  rw [Zsqrtd.norm_def] at h
  linear_combination h

theorem PosSol.eq {z : ℤ√d} (h : PosSol d z) : z.re ^ 2 - d * z.im ^ 2 = -1 := norm_eq h.2.2

theorem PosSol.d_pos {z : ℤ√d} (h : PosSol d z) : 0 < d := by
  have e := h.eq
  by_contra hd
  have : d * z.im ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (sq_nonneg _)
  nlinarith [sq_nonneg z.re]

theorem PosSol.two_le_d {z : ℤ√d} (h : PosSol d z) : 2 ≤ d := by
  have e := h.eq
  have hd := h.d_pos
  obtain ⟨h1, h2, -⟩ := h
  by_contra hc
  have hd1 : d = 1 := by omega
  have hdz : d * z.im ^ 2 = z.im ^ 2 := by
    calc d * z.im ^ 2 = 1 * z.im ^ 2 := congrArg (fun x : ℤ => x * z.im ^ 2) hd1
      _ = z.im ^ 2 := one_mul _
  have h3 : z.re < z.im := by
    by_contra hle
    have := mul_self_le_mul_self h2.le (not_lt.mp hle)
    nlinarith
  have h4 := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ z.re + 1) (by omega : z.re + 1 ≤ z.im)
  nlinarith

theorem IsLeast.im_le {η z : ℤ√d} (hη : IsLeast d η) (hz : PosSol d z) : η.im ≤ z.im := by
  have h1 := hη.2 z hz
  have e1 := hη.1.eq
  have e2 := hz.eq
  have hd := hz.d_pos
  by_contra hc
  have h2 : z.im * z.im < η.im * η.im := mul_self_lt_mul_self hz.2.1.le (not_le.mp hc)
  have h3 : η.re * η.re ≤ z.re * z.re := mul_self_le_mul_self hη.1.1.le h1
  nlinarith [mul_lt_mul_of_pos_left h2 hd]

theorem IsLeast.eq_of_re_le {η z : ℤ√d} (hη : IsLeast d η) (hz : PosSol d z)
    (h : z.re ≤ η.re) : z = η := by
  have h1 : z.re = η.re := le_antisymm h (hη.2 z hz)
  have e1 := hη.1.eq
  have e2 := hz.eq
  have hd := hz.d_pos
  have h2 : z.im ^ 2 = η.im ^ 2 := by
    have : d * z.im ^ 2 = d * η.im ^ 2 := by rw [h1] at e2; linarith
    exact mul_left_cancel₀ hd.ne' this
  have h3 : z.im = η.im := (sq_eq_sq₀ hz.2.1.le hη.1.2.1.le).mp h2
  exact Zsqrtd.ext h1 h3

theorem IsLeast.unique {η η' : ℤ√d} (hη : IsLeast d η) (hη' : IsLeast d η') : η = η' :=
  hη'.eq_of_re_le hη.1 (hη.2 _ hη'.1)

theorem exists_isLeast (h : ∃ z, PosSol d z) : ∃ η, IsLeast d η := by
  classical
  have h' : ∃ n : ℕ, ∃ z, PosSol d z ∧ z.re = n := by
    obtain ⟨z, hz⟩ := h
    exact ⟨z.re.toNat, z, hz, (Int.toNat_of_nonneg hz.1.le).symm⟩
  obtain ⟨z, hz, hzn⟩ := Nat.find_spec h'
  refine ⟨z, hz, fun w hw => ?_⟩
  have h1 := Nat.find_min' h' ⟨w, hw, (Int.toNat_of_nonneg hw.1.le).symm⟩
  have h2 := Int.toNat_of_nonneg hw.1.le
  rw [hzn]
  omega

/-- If `z w = eta^2` for positive solutions `z, w`, then `z = eta`. -/
theorem IsLeast.eq_of_mul_eq_sq {η z w : ℤ√d} (hη : IsLeast d η) (hz : PosSol d z)
    (hw : PosSol d w) (h : z * w = η ^ 2) : z = η := by
  apply hη.eq_of_re_le hz
  have hre : z.re * w.re + d * z.im * w.im = η.re * η.re + d * η.im * η.im := by
    have := congrArg Zsqrtd.re h
    simpa [pow_two, Zsqrtd.re_mul] using this
  by_contra hc
  have a1 := hη.2 w hw
  have a2 := hη.im_le hz
  have a3 := hη.im_le hw
  have hd := hz.d_pos
  have b1 : η.re * η.re < z.re * w.re := mul_lt_mul (not_le.mp hc) a1 hη.1.1 hz.1.le
  have b2 : η.im * η.im ≤ z.im * w.im := mul_le_mul a2 a3 hη.1.2.1.le hz.2.1.le
  nlinarith [mul_le_mul_of_nonneg_left b2 hd.le]

theorem mul_star_of_norm {η : ℤ√d} (h : η.norm = -1) : η * star η = -1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, h]; simp

theorem re_mul_sq (z η : ℤ√d) :
    (z * η ^ 2).re = z.re * (η.re ^ 2 + d * η.im ^ 2) + 2 * d * z.im * (η.re * η.im) := by
  simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

theorem im_mul_sq (z η : ℤ√d) :
    (z * η ^ 2).im = z.im * (η.re ^ 2 + d * η.im ^ 2) + 2 * z.re * (η.re * η.im) := by
  simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

/-- Descent: a positive solution other than `eta` is `eta^2` times a smaller positive solution. -/
theorem descent {η z : ℤ√d} (hη : IsLeast d η) (hz : PosSol d z) (hne : z ≠ η) :
    PosSol d (z * star η ^ 2) ∧ (z * star η ^ 2).im < z.im ∧ z = (z * star η ^ 2) * η ^ 2 := by
  have hback : z = (z * star η ^ 2) * η ^ 2 := by
    have h1 := mul_star_of_norm hη.1.2.2
    calc z = z * (η * star η) ^ 2 := by rw [h1]; ring
      _ = (z * star η ^ 2) * η ^ 2 := by ring
  have e1 := hη.1.eq
  have e2 := hz.eq
  have hd := hz.d_pos
  have hd2 := hz.two_le_d
  have hum : η.re < z.re := by
    by_contra hc
    exact hne (hη.eq_of_re_le hz (not_lt.mp hc))
  obtain ⟨hu, hv, hnη⟩ := hη.1
  obtain ⟨hm, ht, hnz⟩ := hz
  have hvt : η.im < z.im := by
    by_contra hc
    have q1 := mul_self_le_mul_self ht.le (not_lt.mp hc)
    have q2 := mul_self_lt_mul_self hu.le hum
    nlinarith [mul_le_mul_of_nonneg_left q1 hd.le]
  have hre : (z * star η ^ 2).re
      = z.re * (2 * η.re ^ 2 + 1) - 2 * d * z.im * (η.re * η.im) := by
    rw [re_mul_sq]; simp only [Zsqrtd.re_star, Zsqrtd.im_star]; linear_combination (-z.re) * e1
  have him : (z * star η ^ 2).im
      = z.im * (2 * η.re ^ 2 + 1) - 2 * z.re * (η.re * η.im) := by
    rw [im_mul_sq]; simp only [Zsqrtd.re_star, Zsqrtd.im_star]; linear_combination (-z.im) * e1
  have hnorm : (z * star η ^ 2).norm = -1 := by
    rw [Zsqrtd.norm_mul, pow_two, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnη, hnz]; norm_num
  have key1 : (z.im * (2 * η.re ^ 2 + 1)) ^ 2 - (2 * z.re * (η.re * η.im)) ^ 2
      = z.im ^ 2 + 4 * η.re ^ 2 * η.im ^ 2 := by
    linear_combination 4 * η.re ^ 2 * z.im ^ 2 * e1 - 4 * η.re ^ 2 * η.im ^ 2 * e2
  have key2 : (z.re * η.im) ^ 2 - (z.im * η.re) ^ 2 = z.im ^ 2 - η.im ^ 2 := by
    linear_combination η.im ^ 2 * e2 - z.im ^ 2 * e1
  have him_pos : 0 < (z * star η ^ 2).im := by
    rw [him]
    by_contra hc
    have h1 : z.im * (2 * η.re ^ 2 + 1) ≤ 2 * z.re * (η.re * η.im) := by linarith
    have h2 : 0 ≤ z.im * (2 * η.re ^ 2 + 1) := by positivity
    have h3 := mul_self_le_mul_self h2 h1
    have h4 : 0 < z.im ^ 2 + 4 * η.re ^ 2 * η.im ^ 2 := by positivity
    nlinarith
  have him_lt : (z * star η ^ 2).im < z.im := by
    rw [him]
    have h1 : z.im * η.re < z.re * η.im := by
      by_contra hc
      have h2 : 0 ≤ z.re * η.im := by positivity
      have h3 := mul_self_le_mul_self h2 (not_lt.mp hc)
      have h4 := mul_self_lt_mul_self hv.le hvt
      nlinarith
    nlinarith [mul_pos hu (sub_pos.mpr h1)]
  have hre_pos : 0 < (z * star η ^ 2).re := by
    by_contra hc
    have hw : z * (-(star (z * star η ^ 2))) = η ^ 2 := by
      have hz1 := mul_star_of_norm hnz
      simp only [star_mul, star_pow, star_star]
      calc z * -(η ^ 2 * star z) = -(z * star z) * η ^ 2 := by ring
        _ = η ^ 2 := by rw [hz1]; ring
    rcases lt_or_eq_of_le (not_lt.mp hc) with hlt | heq
    · have hwpos : PosSol d (-(star (z * star η ^ 2))) := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [Zsqrtd.re_neg, Zsqrtd.re_star]; linarith
        · simp only [Zsqrtd.im_neg, Zsqrtd.im_star]; linarith
        · rw [Zsqrtd.norm_neg, Zsqrtd.norm_conj, hnorm]
      exact hne (hη.eq_of_mul_eq_sq ⟨hm, ht, hnz⟩ hwpos hw)
    · have e3 := norm_eq hnorm
      rw [heq] at e3
      have h5 : 1 ≤ (z * star η ^ 2).im ^ 2 := by nlinarith
      nlinarith
  exact ⟨⟨hre_pos, him_pos, hnorm⟩, him_lt, hback⟩

theorem exists_odd_pow_aux {η : ℤ√d} (hη : IsLeast d η) :
    ∀ (N : ℕ) (z : ℤ√d), PosSol d z → z.im < N → ∃ k : ℕ, z = η ^ (2 * k + 1) := by
  intro N
  induction N with
  | zero =>
    intro z hz h
    have := hz.2.1
    simp at h
    omega
  | succ N ih =>
    intro z hz h
    by_cases hne : z = η
    · exact ⟨0, by simp [hne]⟩
    · obtain ⟨h1, h2, h3⟩ := descent hη hz hne
      obtain ⟨k, hk⟩ := ih _ h1 (by push_cast at h; omega)
      exact ⟨k + 1, by rw [h3, hk]; ring⟩

/-- Every positive solution is an odd power of the least one. -/
theorem exists_odd_pow {η : ℤ√d} (hη : IsLeast d η) {z : ℤ√d} (hz : PosSol d z) :
    ∃ k : ℕ, z = η ^ (2 * k + 1) :=
  exists_odd_pow_aux hη (z.im.toNat + 1) z hz (by
    have := Int.toNat_of_nonneg hz.2.1.le
    push_cast; omega)

theorem PosSol.mul_sq {η z : ℤ√d} (hη : PosSol d η) (hz : PosSol d z) :
    PosSol d (z * η ^ 2) ∧ z.re < (z * η ^ 2).re ∧ z.im < (z * η ^ 2).im := by
  have hd := hη.d_pos
  obtain ⟨hu, hv, hn⟩ := hη
  obtain ⟨hm, ht, hnz⟩ := hz
  have p1 : 0 < η.re * η.im := mul_pos hu hv
  have p2 : 1 ≤ η.re ^ 2 + d * η.im ^ 2 := by
    have := mul_pos hd (pow_pos hv 2)
    nlinarith [sq_nonneg η.re]
  have q1 : z.re ≤ z.re * (η.re ^ 2 + d * η.im ^ 2) := le_mul_of_one_le_right hm.le p2
  have q2 : 0 < 2 * d * z.im * (η.re * η.im) := mul_pos (mul_pos (mul_pos two_pos hd) ht) p1
  have q3 : z.im ≤ z.im * (η.re ^ 2 + d * η.im ^ 2) := le_mul_of_one_le_right ht.le p2
  have q4 : 0 < 2 * z.re * (η.re * η.im) := mul_pos (mul_pos two_pos hm) p1
  have hnorm : (z * η ^ 2).norm = -1 := by
    rw [Zsqrtd.norm_mul, pow_two, Zsqrtd.norm_mul, hn, hnz]; norm_num
  refine ⟨⟨?_, ?_, hnorm⟩, ?_, ?_⟩
  · rw [re_mul_sq]; linarith
  · rw [im_mul_sq]; linarith
  · rw [re_mul_sq]; linarith
  · rw [im_mul_sq]; linarith

theorem PosSol.odd_pow {η : ℤ√d} (hη : PosSol d η) (k : ℕ) : PosSol d (η ^ (2 * k + 1)) := by
  induction k with
  | zero => simpa using hη
  | succ k ih =>
    have := (hη.mul_sq ih).1
    rwa [show η ^ (2 * k + 1) * η ^ 2 = η ^ (2 * (k + 1) + 1) by ring] at this

theorem PosSol.re_strictMono {η : ℤ√d} (hη : PosSol d η) :
    StrictMono fun k : ℕ => (η ^ (2 * k + 1)).re :=
  strictMono_nat_of_lt_succ fun k => by
    have := (hη.mul_sq (hη.odd_pow k)).2.1
    rwa [show η ^ (2 * k + 1) * η ^ 2 = η ^ (2 * (k + 1) + 1) by ring] at this

theorem PosSol.im_strictMono {η : ℤ√d} (hη : PosSol d η) :
    StrictMono fun k : ℕ => (η ^ (2 * k + 1)).im :=
  strictMono_nat_of_lt_succ fun k => by
    have := (hη.mul_sq (hη.odd_pow k)).2.2
    rwa [show η ^ (2 * k + 1) * η ^ 2 = η ^ (2 * (k + 1) + 1) by ring] at this

theorem norm_pow (η : ℤ√d) (j : ℕ) : (η ^ j).norm = η.norm ^ j :=
  map_pow Zsqrtd.normMonoidHom η j

/-- A power of a solution of norm -1 that again has norm -1 is an odd power. -/
theorem odd_of_norm_pow {η : ℤ√d} (h : η.norm = -1) {j : ℕ} (hj : (η ^ j).norm = -1) : Odd j := by
  by_contra hodd
  rw [norm_pow, h, (Nat.not_odd_iff_even.mp hodd).neg_one_pow] at hj
  norm_num at hj

/-- The rational part of the cube of a solution `x + y sqrt d` of norm -1 is `4x^3 + 3x`. -/
theorem re_cube {z : ℤ√d} (h : z.norm = -1) : (z ^ 3).re = 4 * z.re ^ 3 + 3 * z.re := by
  have e := norm_eq h
  have h3 : z ^ 3 = z * z ^ 2 := by ring
  rw [h3, re_mul_sq]
  linear_combination (-3 * z.re) * e

end NegPell
