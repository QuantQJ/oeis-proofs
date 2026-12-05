import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! The cleared distance polynomial cannot vanish at a transcendental point.
The analytic identification of its argument uses Gelfond–Schneider in the accompanying proof. -/
open Polynomial
namespace GoldenAngle
theorem cleared_distance_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (z : L) (hz : Transcendental K z) (offset left right : ℕ)
    (hl : 0 < left) (hr : 0 < right) (hl' : left ≤ offset) (hr' : right ≤ offset)
    (constant a b : K) (hc : constant ≠ 0) :
    aeval z (monomial offset constant -
      (monomial (offset + left) a + monomial (offset - left) a) +
      (monomial (offset + right) b + monomial (offset - right) b)) ≠ 0 := by
  intro vanishes
  have zero := (transcendental_iff.mp hz) _ vanishes
  have h := congrArg (fun f : K[X] => f.coeff offset) zero
  have h2 : offset - left ≠ offset := by omega
  have h4 : offset - right ≠ offset := by omega
  simp [coeff_monomial, h2, h4, Nat.ne_of_gt hl, Nat.ne_of_gt hr] at h
  exact hc h
#print axioms cleared_distance_ne_zero
end GoldenAngle
