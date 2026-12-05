/-
OEIS A395621: record-setting larger radicands k for the distance of sqrt(k) + sqrt(m) to the
nearest integer (m < k positive nonsquares).

Queued statement: at every term k exactly one nonsquare m < k beats the previous record.

PARTIAL. This file proves only the uniqueness step of the written proof:
if k >= 9 is not a square and s = sqrt(k), then there is at most one positive integer m < k
for which sqrt(k) + sqrt(m) lies within less than 1/(3 s^3) of an integer.
(The hypothesis is written without division: 3 s^3 |sqrt(k) + sqrt(m) - a| < 1, a an integer.)
Not proved here: that for k >= 1600 the previous record is below 1/(3 s^3), the finite range
k < 1600, and hence the statement about the sequence itself.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A395621

/-- One near-integer sum: `s < a < 2 s` and `|a^2 + k - m - 2 a s| * (3 s^3) < a`. -/
theorem challenger_bounds (k m : ℕ) (a : ℤ) (hk : 9 ≤ k) (hm0 : 0 < m) (hmk : m < k)
    (h : 3 * √(k : ℝ) ^ 3 * |√(k : ℝ) + √(m : ℝ) - a| < 1) :
    √(k : ℝ) < a ∧ (a : ℝ) < 2 * √(k : ℝ) ∧
      |(a : ℝ) ^ 2 + k - m - 2 * a * √(k : ℝ)| * (3 * √(k : ℝ) ^ 3) < a := by
  set s := √(k : ℝ) with hs
  set q := √(m : ℝ) with hq
  have hs2 : s ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hq2 : q ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hkm : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs3 : 3 ≤ s := by nlinarith
  have hq1 : 1 ≤ q := by nlinarith
  have hqs : q < s := by nlinarith
  set δ := |s + q - a| with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hs29 : 9 ≤ s ^ 2 := by nlinarith
  have hs3' : 9 * s ≤ s ^ 3 := by nlinarith
  have h1 : 2 * s * δ ≤ 3 * s ^ 3 * δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ0
  have h81 : 81 * δ ≤ 3 * s ^ 3 * δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ0
  have h2 : 1 ≤ (s - q) * (2 * s) := by nlinarith
  have hδsq : δ < s - q := by
    by_contra hc
    push Not at hc
    nlinarith
  have hu : s + q - a ≤ δ := le_abs_self _
  have hl : -δ ≤ s + q - a := neg_abs_le _
  have ha1 : s < a := by linarith
  have ha2 : (a : ℝ) < 2 * s := by linarith
  refine ⟨ha1, ha2, ?_⟩
  have e : (a : ℝ) ^ 2 + k - m - 2 * a * s = (a - s - q) * (a - s + q) := by
    rw [← hs2, ← hq2]; ring
  have e2 : |(a : ℝ) - s - q| = δ := by
    rw [hδ, ← abs_neg]; congr 1; ring
  rw [e, abs_mul, e2, abs_of_pos (by linarith : (0 : ℝ) < a - s + q)]
  have h3 : δ * (a - s + q) ≤ δ * a := mul_le_mul_of_nonneg_left (by linarith) hδ0
  have h4 : δ * (a - s + q) * (3 * s ^ 3) ≤ δ * a * (3 * s ^ 3) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : δ * a * (3 * s ^ 3) = a * (3 * s ^ 3 * δ) := by ring
  have h6 : (a : ℝ) * (3 * s ^ 3 * δ) < a * 1 := mul_lt_mul_of_pos_left h (by linarith)
  linarith

set_option maxHeartbeats 1600000 in
/-- If `k ≥ 9` is not a square, at most one positive `m < k` has `√k + √m` within less than
`1 / (3 √k ^ 3)` of an integer. -/
theorem unique_challenger (k m m' : ℕ) (a a' : ℤ) (hk : 9 ≤ k) (hsq : ¬ IsSquare k)
    (hm0 : 0 < m) (hmk : m < k) (hm0' : 0 < m') (hmk' : m' < k)
    (h : 3 * √(k : ℝ) ^ 3 * |√(k : ℝ) + √(m : ℝ) - a| < 1)
    (h' : 3 * √(k : ℝ) ^ 3 * |√(k : ℝ) + √(m' : ℝ) - a'| < 1) : m = m' := by
  obtain ⟨ha1, ha2, hE⟩ := challenger_bounds k m a hk hm0 hmk h
  obtain ⟨ha1', ha2', hE'⟩ := challenger_bounds k m' a' hk hm0' hmk' h'
  have hirr : Irrational √(k : ℝ) := irrational_sqrt_natCast_iff.mpr hsq
  set s := √(k : ℝ) with hs
  have hs2 : s ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs3 : 3 ≤ s := by nlinarith
  have hs29 : 9 ≤ s ^ 2 := by nlinarith
  have hs3' : 9 * s ^ 2 ≤ s ^ 3 * 3 := by nlinarith
  have hapos : (0 : ℝ) < a := by linarith
  have hapos' : (0 : ℝ) < a' := by linarith
  -- the cross difference vanishes
  set t : ℤ := a ^ 2 + k - m with ht
  set t' : ℤ := a' ^ 2 + k - m' with ht'
  set E : ℝ := (a : ℝ) ^ 2 + k - m - 2 * a * s with hEd
  set E' : ℝ := (a' : ℝ) ^ 2 + k - m' - 2 * a' * s with hEd'
  have hcr : ((t * a' - t' * a : ℤ) : ℝ) = E * a' - E' * a := by
    rw [ht, ht', hEd, hEd']; push_cast; ring
  have hcross : t * a' = t' * a := by
    have hb : |E * a' - E' * a| ≤ |E| * a' + |E'| * a := by
      have := abs_sub (E * a') (E' * a)
      rw [abs_mul, abs_mul, abs_of_pos hapos, abs_of_pos hapos'] at this
      exact this
    have hb1 : |E| * a' * (3 * s ^ 3) < a * a' := by
      have := mul_lt_mul_of_pos_right hE hapos'
      linarith
    have hb2 : |E'| * a * (3 * s ^ 3) < a' * a := by
      have := mul_lt_mul_of_pos_right hE' hapos
      linarith
    have hb3 : (a : ℝ) * a' < 4 * s ^ 2 := by nlinarith
    have hb4 : |E * a' - E' * a| * (3 * s ^ 3) < 8 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 3 * s ^ 3)
      linarith
    have hlt : |E * a' - E' * a| < 1 := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 3 * s ^ 3)
      nlinarith
    have hz : |t * a' - t' * a| < 1 := by
      have : |((t * a' - t' * a : ℤ) : ℝ)| < 1 := by rw [hcr]; exact hlt
      exact_mod_cast this
    have := Int.abs_lt_one_iff.mp hz
    linarith
  -- lowest terms
  have haZ : 0 < a := by exact_mod_cast hapos
  have haZ' : 0 < a' := by exact_mod_cast hapos'
  have hg : 0 < Int.gcd a t := Int.gcd_pos_of_ne_zero_left _ haZ.ne'
  obtain ⟨g, v, u, hg0, hcop, hav, htu⟩ := Int.exists_gcd_one' hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hvpos : (0 : ℝ) < v := by
    have : (a : ℝ) = v * g := by exact_mod_cast hav
    by_contra hc
    push Not at hc
    nlinarith
  have hvdvd : v ∣ a' := by
    have h1 : u * a' = t' * v := by
      have h2 : (u * a') * (g : ℤ) = (t' * v) * g := by
        calc (u * a') * (g : ℤ) = t * a' := by rw [htu]; ring
          _ = t' * a := hcross
          _ = (t' * v) * g := by rw [hav]; ring
      exact mul_right_cancel₀ (by exact_mod_cast hg0.ne') h2
    have h3 : v ∣ a' * u := ⟨t', by rw [mul_comm a' u, h1]; ring⟩
    exact Int.dvd_of_dvd_mul_left_of_gcd_one h3 hcop
  obtain ⟨c', hc'⟩ := hvdvd
  -- the size of v
  set w : ℝ := |(u : ℝ) - 2 * s * v| with hw
  have hEg : E = g * ((u : ℝ) - 2 * s * v) := by
    have h1 : (t : ℝ) = (a : ℝ) ^ 2 + k - m := by rw [ht]; push_cast; ring
    have h2 : (t : ℝ) = u * g := by exact_mod_cast htu
    have h3 : (a : ℝ) = v * g := by exact_mod_cast hav
    rw [hEd, ← h1, h2, h3]; ring
  have hwv : w * (3 * s ^ 3) < v := by
    have h3 : (a : ℝ) = v * g := by exact_mod_cast hav
    rw [hEg, abs_mul, abs_of_pos hgR, h3] at hE
    have : (g : ℝ) * (w * (3 * s ^ 3)) < g * v := by rw [hw]; linarith
    exact lt_of_mul_lt_mul_left this hgR.le
  have hw0 : 0 ≤ w := abs_nonneg _
  have hne : (u : ℝ) - 2 * s * v ≠ 0 := by
    intro h0
    apply hirr
    refine ⟨(u : ℚ) / (2 * v), ?_⟩
    push_cast
    field_simp
    linarith
  have hwv81 : w * 81 ≤ w * (3 * s ^ 3) := mul_le_mul_of_nonneg_left (by nlinarith) hw0
  have hupper : (u : ℝ) - 2 * s * v ≤ w := le_abs_self _
  have hlower : -w ≤ (u : ℝ) - 2 * s * v := neg_abs_le _
  have hsv : 3 * (v : ℝ) ≤ s * v := mul_le_mul_of_nonneg_right hs3 hvpos.le
  have hsum : (0 : ℝ) < u + 2 * s * v := by nlinarith
  have hN : (1 : ℝ) ≤ w * (u + 2 * s * v) := by
    have hNne : (u ^ 2 - 4 * k * v ^ 2 : ℤ) ≠ 0 := by
      intro h0
      have h1 : ((u ^ 2 - 4 * k * v ^ 2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
      have h2 : ((u ^ 2 - 4 * k * v ^ 2 : ℤ) : ℝ) = ((u : ℝ) - 2 * s * v) * (u + 2 * s * v) := by
        push_cast; rw [← hs2]; ring
      rw [h2] at h1
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact hne h3
      · linarith
    have h1 : (1 : ℝ) ≤ |((u ^ 2 - 4 * k * v ^ 2 : ℤ) : ℝ)| := by
      have := Int.one_le_abs hNne
      exact_mod_cast this
    have h2 : ((u ^ 2 - 4 * k * v ^ 2 : ℤ) : ℝ) = ((u : ℝ) - 2 * s * v) * (u + 2 * s * v) := by
      push_cast; rw [← hs2]; ring
    rw [h2, abs_mul, abs_of_pos hsum] at h1
    exact h1
  have hsum2 : (u : ℝ) + 2 * s * v ≤ 5 * s * v := by nlinarith
  have hv2 : 3 * s ^ 2 < 5 * (v : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ w * (5 * s * v) :=
      hN.trans (mul_le_mul_of_nonneg_left hsum2 hw0)
    have h2 : w * (3 * s ^ 3) * (5 * s * v) < v * (5 * s * v) :=
      mul_lt_mul_of_pos_right hwv (by positivity)
    have h3 : 3 * s ^ 3 ≤ w * (5 * s * v) * (3 * s ^ 3) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * s ^ 3)
      linarith
    have h4 : s * (3 * s ^ 2) < s * (5 * (v : ℝ) ^ 2) := by linarith
    exact lt_of_mul_lt_mul_left h4 hs0
  have hv3 : 2 * s < 3 * v := by
    by_contra hc
    push Not at hc
    nlinarith
  -- both a and a' are multiples of v in (s, 2s)
  have haR : (a : ℝ) = v * g := by exact_mod_cast hav
  have haR' : (a' : ℝ) = v * c' := by exact_mod_cast hc'
  have hg3 : (g : ℝ) < 3 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc3 : (c' : ℝ) < 3 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc0 : (0 : ℝ) < c' := by
    by_contra hc
    push Not at hc
    nlinarith
  have hgN : g < 3 := by exact_mod_cast hg3
  have hcZ3 : c' < 3 := by exact_mod_cast hc3
  have hcZ0 : 0 < c' := by exact_mod_cast hc0
  have hgc : (g : ℤ) = c' := by
    have hg12 : g = 1 ∨ g = 2 := by omega
    have hc12 : c' = 1 ∨ c' = 2 := by omega
    rcases hg12 with rfl | rfl <;> rcases hc12 with rfl | rfl
    · rfl
    · exfalso
      push_cast at haR haR'
      nlinarith
    · exfalso
      push_cast at haR haR'
      nlinarith
    · rfl
  have haa : a = a' := by rw [hav, hc', hgc]
  have htt : t = t' := by
    rw [← haa] at hcross
    exact mul_right_cancel₀ haZ.ne' hcross
  have : (m : ℤ) = m' := by
    rw [ht, ht', ← haa] at htt
    linarith
  exact_mod_cast this

end A395621

#print axioms A395621.unique_challenger
