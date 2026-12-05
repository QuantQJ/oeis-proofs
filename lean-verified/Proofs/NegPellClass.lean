/-
Shared lemmas for OEIS A399755 (class count of x^2 - (k^2+1)*(y^2+1) = 0).

Setting: d an integer, eta the least positive solution of u^2 - d*v^2 = -1 in Mathlib's `ℤ√d`
(see NegPell.lean), s a positive integer.  `IsU s u` says that u has norm 1 and that s divides
the coefficient of sqrt(d) in u (these are the images of the a + b*sqrt(d*s^2) with
a^2 - d*s^2*b^2 = 1).  Results: every element of norm -1 can be multiplied by such a u to
eta^(2c+1) with c < e, and c is unique, when k + s*sqrt(d) = eta^e and k^2 + 1 = d*s^2.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.NegPell

namespace NegPell

open Zsqrtd

variable {d : ℤ}

theorem pow_aux {η : ℤ√d} (hη : PosSol d η) (n : ℕ) :
    0 < (η ^ n).re ∧ 0 ≤ (η ^ n).im ∧ (η ^ n).im < (η ^ (n + 1)).im := by
  have hd := hη.d_pos
  obtain ⟨hr, hi, -⟩ := hη
  have step : ∀ z : ℤ√d, 0 < z.re → 0 ≤ z.im →
      0 < (z * η).re ∧ 0 ≤ (z * η).im ∧ z.im < (z * η).im := by
    intro z h1 h2
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
    have a1 := mul_pos h1 hr
    have a2 := mul_nonneg (mul_nonneg hd.le h2) hi.le
    have a3 := mul_pos h1 hi
    have a4 : 0 ≤ z.im * (η.re - 1) := mul_nonneg h2 (by linarith)
    have a5 := mul_nonneg h2 hr.le
    refine ⟨by linarith, by linarith, by nlinarith⟩
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    have h := step (η ^ n) ih.1 ih.2.1
    rw [← pow_succ] at h
    have h' := step (η ^ (n + 1)) h.1 h.2.1
    rw [← pow_succ] at h'
    exact ⟨h.1, h.2.1, h'.2.2⟩

theorem im_pow_strictMono {η : ℤ√d} (hη : PosSol d η) : StrictMono fun n : ℕ => (η ^ n).im :=
  strictMono_nat_of_lt_succ fun n => (pow_aux hη n).2.2

/-- u has norm 1 and s divides the coefficient of sqrt(d). -/
def IsU (s : ℤ) (u : ℤ√d) : Prop := u.norm = 1 ∧ s ∣ u.im

theorem isU_one (s : ℤ) : IsU s (1 : ℤ√d) := ⟨Zsqrtd.norm_one, by simp⟩

theorem isU_mul {s : ℤ} {u v : ℤ√d} (hu : IsU s u) (hv : IsU s v) : IsU s (u * v) :=
  ⟨by rw [Zsqrtd.norm_mul, hu.1, hv.1]; norm_num, by
    rw [Zsqrtd.im_mul]; exact dvd_add (hv.2.mul_left _) (hu.2.mul_right _)⟩

theorem isU_conj {s : ℤ} {u : ℤ√d} (hu : IsU s u) : IsU s (star u) :=
  ⟨by rw [Zsqrtd.norm_conj]; exact hu.1, by rw [Zsqrtd.im_star]; exact dvd_neg.mpr hu.2⟩

theorem isU_neg {s : ℤ} {u : ℤ√d} (hu : IsU s u) : IsU s (-u) :=
  ⟨by rw [Zsqrtd.norm_neg]; exact hu.1, by rw [Zsqrtd.im_neg]; exact dvd_neg.mpr hu.2⟩

theorem isU_pow {s : ℤ} {u : ℤ√d} (hu : IsU s u) (n : ℕ) : IsU s (u ^ n) := by
  induction n with
  | zero => simpa using isU_one (d := d) s
  | succ n ih => rw [pow_succ]; exact isU_mul ih hu

theorem isU_mul_star {s : ℤ} {u : ℤ√d} (hu : IsU s u) : u * star u = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, hu.1]; simp

theorem isU_star_mul {s : ℤ} {u : ℤ√d} (hu : IsU s u) : star u * u = 1 := by
  rw [mul_comm]; exact isU_mul_star hu

theorem cancel_right {z a b : ℤ√d} (hz : z.norm = -1) (h : a * z = b * z) : a = b := by
  have h2 : a * z * star z = b * z * star z := by rw [h]
  rw [mul_assoc, mul_assoc, mul_star_of_norm hz] at h2
  simpa using h2

/-- w can be multiplied by some u (norm 1, s | im) to eta^(2c+1) with c < e. -/
def Reach (s : ℤ) (η : ℤ√d) (e : ℕ) (w : ℤ√d) : Prop :=
  ∃ u : ℤ√d, ∃ c : ℕ, IsU s u ∧ c < e ∧ u * w = η ^ (2 * c + 1)

variable {s : ℤ} {η : ℤ√d} {e : ℕ}

theorem reach_pow (he : 0 < e) (hθ : IsU s (η ^ (2 * e))) (j : ℕ) :
    Reach s η e (η ^ (2 * j + 1)) := by
  refine ⟨star (η ^ (2 * e)) ^ (j / e), j % e, isU_pow (isU_conj hθ) _, Nat.mod_lt _ he, ?_⟩
  have h1 : η ^ (2 * j + 1) = (η ^ (2 * e)) ^ (j / e) * η ^ (2 * (j % e) + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have := Nat.div_add_mod j e
    linarith
  rw [h1, ← mul_assoc, ← mul_pow, isU_star_mul hθ, one_pow, one_mul]

theorem reach_neg {w : ℤ√d} (h : Reach s η e w) : Reach s η e (-w) := by
  obtain ⟨u, c, hu, hc, h⟩ := h
  exact ⟨-u, c, isU_neg hu, hc, by rw [neg_mul_neg, h]⟩

theorem reach_star_pow (hη : PosSol d η) (he : 0 < e) (hθ : IsU s (η ^ (2 * e))) (j : ℕ) :
    Reach s η e (star (η ^ (2 * j + 1))) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨u, c, hu, hc, h⟩ := reach_pow he hθ (e' * (j + 1))
  refine ⟨u * -(η ^ (2 * (e' + 1))) ^ (j + 1), c, isU_mul hu (isU_neg (isU_pow hθ _)), hc, ?_⟩
  have h1 : (η ^ (2 * (e' + 1))) ^ (j + 1)
      = η ^ (2 * (e' * (j + 1)) + 1) * η ^ (2 * j + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2 := mul_star_of_norm (hη.odd_pow j).2.2
  rw [← h, h1]
  calc u * -(η ^ (2 * (e' * (j + 1)) + 1) * η ^ (2 * j + 1)) * star (η ^ (2 * j + 1))
      = -(u * η ^ (2 * (e' * (j + 1)) + 1) * (η ^ (2 * j + 1) * star (η ^ (2 * j + 1)))) := by
        ring
    _ = u * η ^ (2 * (e' * (j + 1)) + 1) := by rw [h2]; ring

/-- Every element of norm -1 reaches some eta^(2c+1), c < e. -/
theorem reach_of_norm (hη : IsLeast d η) (he : 0 < e) (hθ : IsU s (η ^ (2 * e))) {w : ℤ√d}
    (hw : w.norm = -1) : Reach s η e w := by
  have hd := hη.1.two_le_d
  have eq := norm_eq hw
  have him : w.im ≠ 0 := by
    intro h0; rw [h0] at eq; nlinarith [sq_nonneg w.re]
  have hre : w.re ≠ 0 := by
    intro h0; rw [h0] at eq
    have h1 : 0 < w.im ^ 2 := by positivity
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ d - 2 by linarith) (show (0 : ℤ) ≤ w.im ^ 2 - 1 by linarith)]
  rcases lt_or_gt_of_ne hre with hr | hr <;> rcases lt_or_gt_of_ne him with hi | hi
  · have hp : PosSol d (-w) :=
      ⟨by rw [Zsqrtd.re_neg]; linarith, by rw [Zsqrtd.im_neg]; linarith,
        by rw [Zsqrtd.norm_neg]; exact hw⟩
    obtain ⟨j, hj⟩ := exists_odd_pow hη hp
    have := reach_neg (reach_pow he hθ j)
    rwa [← hj, neg_neg] at this
  · have hp : PosSol d (star (-w)) :=
      ⟨by rw [Zsqrtd.re_star, Zsqrtd.re_neg]; linarith,
        by rw [Zsqrtd.im_star, Zsqrtd.im_neg]; linarith,
        by rw [Zsqrtd.norm_conj, Zsqrtd.norm_neg]; exact hw⟩
    obtain ⟨j, hj⟩ := exists_odd_pow hη hp
    have h3 : -w = star (η ^ (2 * j + 1)) := by rw [← hj, star_star]
    have := reach_neg (reach_star_pow hη.1 he hθ j)
    rwa [← h3, neg_neg] at this
  · have hp : PosSol d (star w) :=
      ⟨by rw [Zsqrtd.re_star]; linarith, by rw [Zsqrtd.im_star]; linarith,
        by rw [Zsqrtd.norm_conj]; exact hw⟩
    obtain ⟨j, hj⟩ := exists_odd_pow hη hp
    have h3 : w = star (η ^ (2 * j + 1)) := by rw [← hj, star_star]
    rw [h3]
    exact reach_star_pow hη.1 he hθ j
  · obtain ⟨j, hj⟩ := exists_odd_pow hη (⟨hr, hi, hw⟩ : PosSol d w)
    rw [hj]
    exact reach_pow he hθ j

/-- The exponent class c < e is unique. -/
theorem exp_unique (hη : PosSol d η)
    (hmin : ∀ m : ℕ, 0 < m → m < e → ¬ s ∣ (η ^ (2 * m)).im)
    {u : ℤ√d} (hu : IsU s u) {c c' : ℕ} (hc : c < e) (hc' : c' < e)
    (h : u * η ^ (2 * c + 1) = η ^ (2 * c' + 1)) : c = c' := by
  by_contra hne
  have hz := (hη.odd_pow c).2.2
  have hz' := (hη.odd_pow c').2.2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : η ^ (2 * c' + 1) = η ^ (2 * (c' - c)) * η ^ (2 * c + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h1] at h
    have h2 := cancel_right hz h
    exact hmin (c' - c) (by omega) (by omega) (by rw [← h2]; exact hu.2)
  · have h1 : η ^ (2 * c + 1) = η ^ (2 * (c - c')) * η ^ (2 * c' + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, ← mul_assoc] at h
    have h2 : u * η ^ (2 * (c - c')) = 1 := cancel_right hz' (by rw [h, one_mul])
    have h3 : η ^ (2 * (c - c')) = star u := by
      calc η ^ (2 * (c - c')) = star u * (u * η ^ (2 * (c - c'))) := by
            rw [← mul_assoc, isU_star_mul hu, one_mul]
        _ = star u := by rw [h2, mul_one]
    exact hmin (c - c') (by omega) (by omega) (by rw [h3]; exact (isU_conj hu).2)

/-- If k^2 + 1 = d*s^2 and k + s*sqrt(d) = eta^e, then e > 0, eta^(2e) has s | im, and no
eta^(2m) with 0 < m < e has s | im. -/
theorem structure_of_eq {k : ℤ} (hk : 0 < k) (hs : 0 < s) (h : k ^ 2 + 1 = d * s ^ 2)
    (hη : PosSol d η) (he : (⟨k, s⟩ : ℤ√d) = η ^ e) :
    0 < e ∧ IsU s (η ^ (2 * e)) ∧ ∀ m : ℕ, 0 < m → m < e → ¬ s ∣ (η ^ (2 * m)).im := by
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      have h1 := congrArg Zsqrtd.im he
      rw [pow_zero, Zsqrtd.im_one] at h1
      have h2 : s = 0 := h1
      linarith
    · exact h0
  have hn : (⟨k, s⟩ : ℤ√d).norm = -1 := by
    rw [Zsqrtd.norm_def]
    show k * k - d * s * s = -1
    linear_combination h
  have hsq : η ^ (2 * e) = (⟨k, s⟩ : ℤ√d) * ⟨k, s⟩ := by
    rw [he, ← pow_add]; congr 1; omega
  have him : (η ^ (2 * e)).im = k * s + s * k := by rw [hsq, Zsqrtd.im_mul]
  refine ⟨he0, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hsq, Zsqrtd.norm_mul, hn]; norm_num
    · rw [him]; exact ⟨2 * k, by ring⟩
  · rintro m hm hme ⟨b, hb⟩
    have hlt : (η ^ (2 * m)).im < (η ^ (2 * e)).im :=
      im_pow_strictMono hη (show 2 * m < 2 * e by omega)
    have hpos : (η ^ 0).im < (η ^ (2 * m)).im :=
      im_pow_strictMono hη (show 0 < 2 * m by omega)
    rw [pow_zero, Zsqrtd.im_one] at hpos
    have hnorm : (η ^ (2 * m)).norm = 1 := by
      rw [norm_pow, hη.2.2, pow_mul]; norm_num
    have ha := (pow_aux hη (2 * m)).1
    have E := Zsqrtd.norm_def (η ^ (2 * m))
    rw [hnorm, hb] at E
    rw [hb] at hpos hlt
    rw [him] at hlt
    generalize (η ^ (2 * m)).re = a at ha E
    have hb0 : 0 < b := by
      by_contra hcon
      have := mul_nonneg hs.le (show (0 : ℤ) ≤ -b by linarith)
      linarith
    have hb2 : b < 2 * k := by
      by_contra hcon
      have := mul_nonneg hs.le (show (0 : ℤ) ≤ b - 2 * k by linarith)
      linarith
    have E' : a * a = (k ^ 2 + 1) * b ^ 2 + 1 := by
      linear_combination (-1 : ℤ) * E - b ^ 2 * h
    have hkb := mul_pos hk hb0
    rcases le_or_gt a (k * b) with h1 | h1
    · nlinarith [mul_self_le_mul_self ha.le h1, sq_nonneg b]
    · nlinarith [mul_self_le_mul_self (show (0 : ℤ) ≤ k * b + 1 by linarith)
        (show k * b + 1 ≤ a by linarith), mul_pos hb0 (show (0 : ℤ) < 2 * k - b by linarith)]

end NegPell
