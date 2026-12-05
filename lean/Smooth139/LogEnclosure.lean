/-
Integer enclosures of logarithms and the rounding of `C log p`.

This file follows the functions `log_interval` and `rounds` of
`height-certificate/replay.py` in the artifact of "Unconditional Completeness Certificates for
Consecutive Smooth Numbers" (Zenodo record 24842341).

For `1 ≤ num / den ≤ 2`, put `t = (num - den) / (num + den) ≤ 1/3`.  Then
`log (num / den) = 2 ∑_{k ≥ 0} t ^ (2k+1) / (2k+1)`.  The loop `logLoop` carries integer bounds
`low ≤ S t ^ j ≤ high` for the current odd `j` and `lo ≤ S ∑_{odd j' < j} t ^ j' / j' ≤ hi` for the
partial sum, and returns `(2 lo, 2 (hi + 2 high))`.

Main results:

* `logInterval_sound`: the pair returned by `logInterval num den S fuel` encloses
  `S * (log num - log den)`.
* `roundOne_sound`: if the test computed by `roundOne` succeeds, the integer `t` it returns
  satisfies `|t - C * log p| ≤ 1/2`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Smooth139

/-! ### The integer loop -/

/-- `⌈x / y⌉` for natural numbers, `y > 0`. -/
def ceilDiv (x y : ℕ) : ℕ := (x + y - 1) / y

lemma le_ceilDiv_mul (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ ceilDiv x y * y := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  have h3 : y * ((x + y - 1) / y) = (x + y - 1) / y * y := Nat.mul_comm _ _
  omega

/-- The loop of `log_interval`.  The state is `(lo, hi, low, high, j)`; the loop stops when
`high ≤ 2` (or when the fuel is exhausted).  The two further stopping tests `high < low` and
`hi < lo` never succeed on enclosures; they keep the intermediate values evaluated. -/
def logLoop (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi, _, high, _ => (2 * lo, 2 * (hi + 2 * high))
  | fuel + 1, lo, hi, low, high, j =>
      if high ≤ 2 ∨ high < low ∨ hi < lo then (2 * lo, 2 * (hi + 2 * high))
      else logLoop a b fuel (lo + low / j) (hi + ceilDiv high j) (low * a * a / (b * b))
        (ceilDiv (high * a * a) (b * b)) (j + 2)

/-- `log_interval(num, den, S)`: integers enclosing `S * log (num / den)`. -/
def logInterval (num den S fuel : ℕ) : ℕ × ℕ :=
  logLoop (num - den) (num + den) fuel 0 0 ((num - den) * S / (num + den))
    (ceilDiv ((num - den) * S) (num + den)) 1

/-- One step of `rounds`: from an enclosure `lh` of `S * log 2`, with `S = C * guard`, compute
the nearest integer `t` to `C * log p` and test that the enclosure of `S * log p` certifies it. -/
def roundOne (S guard fuel : ℕ) (lh : ℕ × ℕ) (p : ℕ) : ℕ × Bool :=
  let k := Nat.log 2 p
  let ab := logInterval p (2 ^ k) S fuel
  let a := ab.1 + k * lh.1
  let b := ab.2 + k * lh.2
  let t := (a + b + guard) / (2 * guard)
  (t, decide (2 * t * guard ≤ 2 * a + guard ∧ 2 * b ≤ (2 * t + 1) * guard ∧
    2 ^ k ≤ p ∧ p ≤ 2 * 2 ^ k))

/-! ### The series -/

/-- The partial sum `∑_{k < i} t ^ (2k+1) / (2k+1)`. -/
noncomputable def atanhPartial (t : ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

lemma atanhPartial_zero (t : ℝ) : atanhPartial t 0 = 0 := by simp [atanhPartial]

lemma atanhPartial_succ (t : ℝ) (i : ℕ) :
    atanhPartial t (i + 1) = atanhPartial t i + t ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  simp [atanhPartial, Finset.sum_range_succ]

/-- Partial sums with a geometric tail bound enclose `log (1 + t) - log (1 - t)` for
`0 ≤ t ≤ 1/3`. -/
lemma atanh_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) (i : ℕ) :
    2 * atanhPartial t i ≤ Real.log (1 + t) - Real.log (1 - t) ∧
      Real.log (1 + t) - Real.log (1 - t) ≤ 2 * atanhPartial t i + 4 * t ^ (2 * i + 1) := by
  have habs : |t| < 1 := by rw [abs_of_nonneg h0]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1) with hf
  have hpart : ∑ k ∈ Finset.range i, f k = 2 * atanhPartial t i := by
    unfold atanhPartial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf]
    ring
  have hnn : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
  constructor
  · rw [← hpart]
    exact sum_le_hasSum _ (fun k _ => hnn k) hs
  · have htail := (hasSum_nat_add_iff' i).mpr hs
    have hgeo : HasSum (fun k : ℕ => 2 * t ^ (2 * i + 1) * (t ^ 2) ^ k)
        (2 * t ^ (2 * i + 1) * (1 - t ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have hterm : ∀ k, f (k + i) ≤ 2 * t ^ (2 * i + 1) * (t ^ 2) ^ k := by
      intro k
      simp only [hf]
      have e : t ^ (2 * (k + i) + 1) = t ^ (2 * i + 1) * (t ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have hk : (0 : ℝ) ≤ ((k + i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1' : (1 : ℝ) / (2 * ((k + i : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hpos : 0 ≤ t ^ (2 * i + 1) * (t ^ 2) ^ k := by positivity
      nlinarith
    have hle := hasSum_le hterm htail hgeo
    rw [hpart] at hle
    have h3 : (1 - t ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h4 : 2 * t ^ (2 * i + 1) * (1 - t ^ 2)⁻¹ ≤ 2 * t ^ (2 * i + 1) * 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

/-! ### Soundness of the loop -/

theorem logLoop_sound (a b S : ℕ) (hb : 0 < b) (h3 : 3 * a ≤ b) :
    ∀ (fuel lo hi low high i : ℕ),
      (low : ℝ) ≤ S * ((a : ℝ) / b) ^ (2 * i + 1) →
      (S : ℝ) * ((a : ℝ) / b) ^ (2 * i + 1) ≤ high →
      (lo : ℝ) ≤ S * atanhPartial ((a : ℝ) / b) i →
      (S : ℝ) * atanhPartial ((a : ℝ) / b) i ≤ hi →
      ((logLoop a b fuel lo hi low high (2 * i + 1)).1 : ℝ) ≤
          S * (Real.log (1 + (a : ℝ) / b) - Real.log (1 - (a : ℝ) / b)) ∧
        (S : ℝ) * (Real.log (1 + (a : ℝ) / b) - Real.log (1 - (a : ℝ) / b)) ≤
          ((logLoop a b fuel lo hi low high (2 * i + 1)).2 : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set t : ℝ := (a : ℝ) / b with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 3 := by
    rw [ht, div_le_iff₀ hbR]
    have : ((3 * a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h3
    push_cast at this
    linarith
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  -- the exit values are sound in every state satisfying the invariant
  have hexit : ∀ (lo hi high i : ℕ), (S : ℝ) * t ^ (2 * i + 1) ≤ high →
      (lo : ℝ) ≤ S * atanhPartial t i → (S : ℝ) * atanhPartial t i ≤ hi →
      (((2 * lo : ℕ) : ℝ) ≤ S * (Real.log (1 + t) - Real.log (1 - t))) ∧
        (S : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) ≤ ((2 * (hi + 2 * high) : ℕ) : ℝ) := by
    intro lo hi high i h2 h3 h4
    obtain ⟨hl, hu⟩ := atanh_bounds ht0 ht1 i
    have hl' := mul_le_mul_of_nonneg_left hl hS
    have hu' := mul_le_mul_of_nonneg_left hu hS
    push_cast
    constructor <;> nlinarith
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi low high i _ h2 h3 h4
    simpa [logLoop] using hexit lo hi high i h2 h3 h4
  | succ fuel ih =>
    intro lo hi low high i h1 h2 h3 h4
    unfold logLoop
    split_ifs with hstop
    · exact hexit lo hi high i h2 h3 h4
    · have hj : 2 * i + 1 + 2 = 2 * (i + 1) + 1 := by ring
      rw [hj]
      have hjR : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by positivity
      have hbb : (0 : ℝ) < ((b * b : ℕ) : ℝ) := by positivity
      have hpow : t ^ (2 * (i + 1) + 1) = t ^ (2 * i + 1) * t ^ 2 := by
        rw [← pow_add]
        congr 1
      have ht2 : t ^ 2 = ((a * a : ℕ) : ℝ) / ((b * b : ℕ) : ℝ) := by
        rw [ht]; push_cast; rw [div_pow]; ring
      apply ih
      · -- low
        calc ((low * a * a / (b * b) : ℕ) : ℝ) ≤ ((low * a * a : ℕ) : ℝ) / ((b * b : ℕ) : ℝ) :=
              Nat.cast_div_le
          _ = (low : ℝ) * t ^ 2 := by rw [ht2]; push_cast; ring
          _ ≤ S * t ^ (2 * i + 1) * t ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = S * t ^ (2 * (i + 1) + 1) := by rw [hpow]; ring
      · -- high
        have hc := le_ceilDiv_mul (high * a * a) (Nat.mul_pos hb hb)
        have hc' : ((high * a * a : ℕ) : ℝ) ≤
            ((ceilDiv (high * a * a) (b * b) : ℕ) : ℝ) * ((b * b : ℕ) : ℝ) := by exact_mod_cast hc
        calc (S : ℝ) * t ^ (2 * (i + 1) + 1) = S * t ^ (2 * i + 1) * t ^ 2 := by rw [hpow]; ring
          _ ≤ (high : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((high * a * a : ℕ) : ℝ) / ((b * b : ℕ) : ℝ) := by rw [ht2]; push_cast; ring
          _ ≤ _ := by rw [div_le_iff₀ hbb]; exact hc'
      · -- lo
        rw [atanhPartial_succ, mul_add]
        have h5 : ((low / (2 * i + 1) : ℕ) : ℝ) ≤ S * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
          calc ((low / (2 * i + 1) : ℕ) : ℝ) ≤ (low : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := Nat.cast_div_le
            _ ≤ (S * t ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right h1 hjR.le
            _ = S * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by push_cast; ring
        push_cast at h5 ⊢
        linarith
      · -- hi
        rw [atanhPartial_succ, mul_add]
        have hc := le_ceilDiv_mul high (by omega : 0 < 2 * i + 1)
        have hc' : (high : ℝ) ≤ ((ceilDiv high (2 * i + 1) : ℕ) : ℝ) * ((2 * i + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
        have h5 : (S : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤
            ((ceilDiv high (2 * i + 1) : ℕ) : ℝ) := by
          calc (S : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
                = (S * t ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (high : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h2 hjR.le
            _ ≤ _ := by rw [div_le_iff₀ hjR]; exact hc'
        push_cast at h5 ⊢
        linarith

/-- The pair returned by `logInterval num den S fuel` encloses `S * (log num - log den)`, for
`0 < den ≤ num ≤ 2 den`. -/
theorem logInterval_sound {num den : ℕ} (S fuel : ℕ) (hden : 0 < den) (hle : den ≤ num)
    (h2 : num ≤ 2 * den) :
    ((logInterval num den S fuel).1 : ℝ) ≤ S * (Real.log num - Real.log den) ∧
      (S : ℝ) * (Real.log num - Real.log den) ≤ ((logInterval num den S fuel).2 : ℝ) := by
  have hb : 0 < num + den := by omega
  have h3 : 3 * (num - den) ≤ num + den := by omega
  have hbR : (0 : ℝ) < ((num + den : ℕ) : ℝ) := by exact_mod_cast hb
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hnumR : (0 : ℝ) < num := by exact_mod_cast (by omega : 0 < num)
  have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - den := Nat.cast_sub hle
  have hlog : Real.log (1 + ((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ)) -
      Real.log (1 - ((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ)) =
      Real.log num - Real.log den := by
    have e1 : 1 + ((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ) =
        2 * num / ((num + den : ℕ) : ℝ) := by
      rw [hsub]; push_cast; field_simp; ring
    have e2 : 1 - ((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ) =
        2 * den / ((num + den : ℕ) : ℝ) := by
      rw [hsub]; push_cast; field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) hbR.ne', Real.log_div (by positivity) hbR.ne',
      Real.log_mul (by norm_num) hnumR.ne', Real.log_mul (by norm_num) hdenR.ne']
    ring
  have := logLoop_sound (num - den) (num + den) S hb h3 fuel 0 0
    ((num - den) * S / (num + den)) (ceilDiv ((num - den) * S) (num + den)) 0 ?_ ?_ ?_ ?_
  · rw [hlog] at this
    exact this
  · calc (((num - den) * S / (num + den) : ℕ) : ℝ)
        ≤ (((num - den) * S : ℕ) : ℝ) / ((num + den : ℕ) : ℝ) := Nat.cast_div_le
      _ = S * (((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ)) ^ (2 * 0 + 1) := by
          push_cast; ring
  · have hc := le_ceilDiv_mul ((num - den) * S) hb
    have hc' : (((num - den) * S : ℕ) : ℝ) ≤
        ((ceilDiv ((num - den) * S) (num + den) : ℕ) : ℝ) * ((num + den : ℕ) : ℝ) := by
      exact_mod_cast hc
    calc (S : ℝ) * (((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ)) ^ (2 * 0 + 1)
        = (((num - den) * S : ℕ) : ℝ) / ((num + den : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by rw [div_le_iff₀ hbR]; exact hc'
  · simp [atanhPartial_zero]
  · simp [atanhPartial_zero]

/-! ### Soundness of the rounding -/

/-- If the test of `roundOne` succeeds, with `lh` enclosing `S * log 2` and `S = C * guard`,
then the returned integer is within `1/2` of `C * log p`. -/
theorem roundOne_sound {C guard fuel : ℕ} (hg : 0 < guard) {lh : ℕ × ℕ}
    (hlh : (lh.1 : ℝ) ≤ ((C * guard : ℕ) : ℝ) * Real.log 2 ∧
      ((C * guard : ℕ) : ℝ) * Real.log 2 ≤ lh.2)
    {p : ℕ} (hok : (roundOne (C * guard) guard fuel lh p).2 = true) :
    |(((roundOne (C * guard) guard fuel lh p).1 : ℤ) : ℝ) - C * Real.log p| ≤ 1 / 2 := by
  simp only [roundOne, decide_eq_true_eq] at hok ⊢
  set k := Nat.log 2 p with hk
  set ab := logInterval p (2 ^ k) (C * guard) fuel with hab
  set a := ab.1 + k * lh.1 with ha
  set b := ab.2 + k * lh.2 with hb
  set t := (a + b + guard) / (2 * guard) with ht
  obtain ⟨h1, h2, h3, h4⟩ := hok
  obtain ⟨hlo, hhi⟩ := logInterval_sound (C * guard) fuel (by positivity : 0 < 2 ^ k) h3 h4
  rw [← hab] at hlo hhi
  have hlogk : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlogk] at hlo hhi
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- a ≤ S log p ≤ b
  have hA : (a : ℝ) ≤ ((C * guard : ℕ) : ℝ) * Real.log p := by
    have := mul_le_mul_of_nonneg_left hlh.1 hkR
    rw [ha]; push_cast at hlo this ⊢
    nlinarith
  have hB : ((C * guard : ℕ) : ℝ) * Real.log p ≤ b := by
    have := mul_le_mul_of_nonneg_left hlh.2 hkR
    rw [hb]; push_cast at hhi this ⊢
    nlinarith
  have hgR : (0 : ℝ) < guard := by exact_mod_cast hg
  have h1R : 2 * (t : ℝ) * guard ≤ 2 * a + guard := by exact_mod_cast h1
  have h2R : 2 * (b : ℝ) ≤ (2 * t + 1) * guard := by exact_mod_cast h2
  push_cast at hA hB
  rw [Int.cast_natCast, abs_le]
  constructor
  · -- C log p ≤ t + 1/2
    have : 2 * ((C : ℝ) * Real.log p) * guard ≤ (2 * t + 1) * guard := by nlinarith
    have := le_of_mul_le_mul_right this hgR
    linarith
  · -- t - 1/2 ≤ C log p
    have : (2 * t - 1) * (guard : ℝ) ≤ 2 * ((C : ℝ) * Real.log p) * guard := by nlinarith
    have := le_of_mul_le_mul_right this hgR
    linarith

end Smooth139

#print axioms Smooth139.logInterval_sound
#print axioms Smooth139.roundOne_sound
