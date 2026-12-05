/-
OEIS A396911: Shortest path indices during walk over golden ratio phyllotaxis starting at the
center.  The points are P(k) = (sqrt(k)*cos(k*theta), sqrt(k)*sin(k*theta)), k = 0, 1, 2, ...,
with theta the golden angle Pi*(3 - sqrt(5)) (A131988); from the current point the walk moves to
the closest unvisited point.

Statement of the comment (answer to the question "Can ties occur between multiple closest
candidate points?"): no.  For every h, the distances from P(h) to the other points P(j), j != h,
are pairwise distinct; hence the closest unvisited point is always unique.

What is proved here.
* `no_ties`, `no_ties_coords`, `nearest_unique` are proved from ONE explicit hypothesis,
  `GelfondSchneider`: the statement of the Gelfond-Schneider theorem (if a and b are algebraic
  numbers, a is not 0 or 1 and b is not rational, then a^b is transcendental), for the principal
  value of a^b.  Mathlib does not contain this theorem; it is not proved in Lean here.  It is used
  once, for (-1)^(3 - sqrt 5) = exp(i*Pi*(3 - sqrt 5)).
* Everything else is checked by Lean: the identification of the points with sqrt(k)*z^k,
  z = exp(i*theta); the formula for the squared distances; and the fact that the resulting
  polynomial relation with algebraic coefficients and nonzero constant term j - k cannot hold
  at a transcendental z.
* NOT proved here: that a closest unvisited point exists at every step (only its uniqueness).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A396911
open Polynomial Complex ComplexConjugate

/-- The golden angle `π (3 - √5)` in radians. -/
noncomputable def θ : ℝ := Real.pi * (3 - Real.sqrt 5)

/-- First coordinate of the `k`-th point of the spiral. -/
noncomputable def x (k : ℕ) : ℝ := Real.sqrt k * Real.cos (k * θ)

/-- Second coordinate of the `k`-th point of the spiral. -/
noncomputable def y (k : ℕ) : ℝ := Real.sqrt k * Real.sin (k * θ)

/-- The `k`-th point of the spiral, as a complex number (the distance of `ℂ` is the Euclidean
distance of the plane). -/
noncomputable def pt (k : ℕ) : ℂ := ⟨x k, y k⟩

/-- The statement of the Gelfond–Schneider theorem (for the principal value of `a ^ b`). -/
def GelfondSchneider : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → a ≠ 0 → a ≠ 1 → IsAlgebraic ℚ b → (∀ q : ℚ, b ≠ (q : ℂ)) →
    Transcendental ℚ (a ^ b)

/-- A relation `c - a (z^l + z^(-l)) + b (z^r + z^(-r)) = 0` with `l, r > 0` and `c ≠ 0` cannot
hold at a point `z` transcendental over the field of the coefficients. -/
theorem core {K L : Type*} [Field K] [Field L] [Algebra K L] (z w : L)
    (hz : Transcendental K z) (hzw : z * w = 1) (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (c a b : K) (hc : c ≠ 0) :
    algebraMap K L c - algebraMap K L a * (z ^ l + w ^ l)
      + algebraMap K L b * (z ^ r + w ^ r) ≠ 0 := by
  intro h0
  have e1 : z ^ (l + r) * w ^ l = z ^ r := by
    rw [pow_add, mul_comm (z ^ l), mul_assoc, ← mul_pow, hzw, one_pow, mul_one]
  have e2 : z ^ (l + r) * w ^ r = z ^ l := by
    rw [pow_add, mul_assoc, ← mul_pow, hzw, one_pow, mul_one]
  have hval : aeval z (monomial (l + r) c - (monomial (l + r + l) a + monomial r a)
      + (monomial (l + r + r) b + monomial l b) : K[X]) = 0 := by
    have : aeval z (monomial (l + r) c - (monomial (l + r + l) a + monomial r a)
        + (monomial (l + r + r) b + monomial l b) : K[X])
        = z ^ (l + r) * (algebraMap K L c - algebraMap K L a * (z ^ l + w ^ l)
          + algebraMap K L b * (z ^ r + w ^ r)) := by
      simp only [map_sub, map_add, aeval_monomial]
      linear_combination (algebraMap K L a) * e1 - (algebraMap K L b) * e2
    rw [this, h0, mul_zero]
  have hzero := (transcendental_iff.mp hz) _ hval
  have hcoef := congrArg (fun f : K[X] => f.coeff (l + r)) hzero
  have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.mp hl
  have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr
  simp [coeff_monomial, hl0, hr0] at hcoef
  exact hc hcoef

/-- The squared-distance computation, as an identity in a commutative ring. -/
theorem alg (z w sj sh J H : ℂ) (j l : ℕ) (hzw : z * w = 1) (hJ : sj * sj = J)
    (hH : sh * sh = H) :
    (sj * z ^ j - sh * z ^ (j + l)) * (sj * w ^ j - sh * w ^ (j + l))
      = J + H - sh * sj * (z ^ l + w ^ l) := by
  have eE : z ^ j * w ^ j = 1 := by rw [← mul_pow, hzw, one_pow]
  have eF : z ^ l * w ^ l = 1 := by rw [← mul_pow, hzw, one_pow]
  linear_combination (sj * sj + sh * sh * z ^ l * w ^ l - sj * sh * (w ^ l + z ^ l)) * eE + hJ
    + sh * sh * eF + hH

/-- `z = exp(i θ)`. -/
noncomputable def z : ℂ := exp (θ * I)

/-- The field of algebraic numbers inside `ℂ`. -/
noncomputable abbrev K : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem sqrt_mem (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) ∈ K := by
  rw [mem_algebraicClosure_iff']
  apply IsIntegral.of_pow (n := 2) two_pos
  have h : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp
  rw [h]
  exact mem_algebraicClosure_iff'.mp (natCast_mem K n)

theorem z_eq_cpow : z = (-1 : ℂ) ^ (((3 - Real.sqrt 5 : ℝ)) : ℂ) := by
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]
  unfold z θ
  congr 1
  push_cast
  ring

theorem transcendental_z (hGS : GelfondSchneider) : Transcendental ℚ z := by
  rw [z_eq_cpow]
  apply hGS
  · exact mem_algebraicClosure_iff.mp (neg_mem (one_mem K))
  · norm_num
  · norm_num
  · apply mem_algebraicClosure_iff.mp
    have h := sub_mem (natCast_mem K 3) (sqrt_mem 5)
    simpa using h
  · intro q hq
    have hirr : Irrational (3 - Real.sqrt 5) := by
      have h5 : Irrational (Real.sqrt ((5 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
      simpa using h5.natCast_sub 3
    have hq' : (3 - Real.sqrt 5 : ℝ) = (q : ℝ) := by exact_mod_cast hq
    exact hirr ⟨q, hq'.symm⟩

theorem z_mul_conj : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, z, norm_exp_ofReal_mul_I]
  simp

theorem pt_eq (k : ℕ) : pt k = (Real.sqrt k : ℂ) * z ^ k := by
  have hz : z ^ k = exp (((k * θ : ℝ) : ℂ) * I) := by
    unfold z
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hz]
  apply Complex.ext
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re]; rfl
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im]; rfl

theorem conj_pt (k : ℕ) : conj (pt k) = (Real.sqrt k : ℂ) * (conj z) ^ k := by
  rw [pt_eq, map_mul, map_pow, conj_ofReal]

theorem sqrt_mul_self (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) * (Real.sqrt n : ℝ) = (n : ℂ) := by
  rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp

theorem sqrt_prod (h j : ℕ) :
    ((Real.sqrt ((h * j : ℕ) : ℝ) : ℝ) : ℂ) = (Real.sqrt h : ℝ) * (Real.sqrt j : ℝ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg h), ofReal_mul]

/-- `|P(j) - P(h)|^2 = j + h - sqrt(h j) (z^l + z^(-l))` with `l = |j - h| > 0`. -/
theorem sqdist (j h : ℕ) (hjh : j ≠ h) : ∃ l : ℕ, 0 < l ∧
    (pt j - pt h) * conj (pt j - pt h)
      = (j : ℂ) + h - (Real.sqrt ((h * j : ℕ) : ℝ) : ℂ) * (z ^ l + (conj z) ^ l) := by
  rcases Nat.lt_or_gt_of_ne hjh with hlt | hgt
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨l + 1, Nat.succ_pos l, ?_⟩
    rw [map_sub, conj_pt, conj_pt, pt_eq, pt_eq, sqrt_prod]
    have h := alg z (conj z) (Real.sqrt j : ℝ) (Real.sqrt ((j + l + 1 : ℕ) : ℝ) : ℝ) j
      ((j + l + 1 : ℕ) : ℂ) j (l + 1) z_mul_conj (sqrt_mul_self j) (sqrt_mul_self (j + l + 1))
    linear_combination h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    refine ⟨l + 1, Nat.succ_pos l, ?_⟩
    rw [map_sub, conj_pt, conj_pt, pt_eq, pt_eq, sqrt_prod]
    have h' := alg z (conj z) (Real.sqrt h : ℝ) (Real.sqrt ((h + l + 1 : ℕ) : ℝ) : ℝ) h
      ((h + l + 1 : ℕ) : ℂ) h (l + 1) z_mul_conj (sqrt_mul_self h) (sqrt_mul_self (h + l + 1))
    linear_combination h'

/-- No ties: from the point `P(h)`, two different other points are never at the same distance. -/
theorem no_ties (hGS : GelfondSchneider) (h j k : ℕ) (hj : j ≠ h) (hk : k ≠ h) (hjk : j ≠ k) :
    dist (pt h) (pt j) ≠ dist (pt h) (pt k) := by
  intro heq
  rw [dist_comm (pt h) (pt j), dist_comm (pt h) (pt k), Complex.dist_eq, Complex.dist_eq] at heq
  have h2 : (pt j - pt h) * conj (pt j - pt h) = (pt k - pt h) * conj (pt k - pt h) := by
    rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, heq]
  obtain ⟨l, hl, e1⟩ := sqdist j h hj
  obtain ⟨r, hr, e2⟩ := sqdist k h hk
  rw [e1, e2] at h2
  have hzK : Transcendental K z := fun halg => transcendental_z hGS (halg.restrictScalars ℚ)
  have hc : ((j : K) - (k : K)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have key := core (K := K) (L := ℂ) z (conj z) hzK z_mul_conj l r hl hr ((j : K) - (k : K))
    ⟨_, sqrt_mem (h * j)⟩ ⟨_, sqrt_mem (h * k)⟩ hc
  apply key
  have ec : algebraMap K ℂ ((j : K) - (k : K)) = (j : ℂ) - (k : ℂ) := by simp
  have ea : algebraMap K ℂ (⟨_, sqrt_mem (h * j)⟩ : K)
      = ((Real.sqrt ((h * j : ℕ) : ℝ) : ℝ) : ℂ) := rfl
  have eb : algebraMap K ℂ (⟨_, sqrt_mem (h * k)⟩ : K)
      = ((Real.sqrt ((h * k : ℕ) : ℝ) : ℝ) : ℂ) := rfl
  rw [ec, ea, eb]
  linear_combination h2

/-- The same statement with the squared Euclidean distances written in coordinates. -/
theorem no_ties_coords (hGS : GelfondSchneider) (h j k : ℕ) (hj : j ≠ h) (hk : k ≠ h)
    (hjk : j ≠ k) :
    (x h - x j) ^ 2 + (y h - y j) ^ 2 ≠ (x h - x k) ^ 2 + (y h - y k) ^ 2 := by
  intro heq
  apply no_ties hGS h j k hj hk hjk
  rw [dist_eq_re_im, dist_eq_re_im]
  show Real.sqrt ((x h - x j) ^ 2 + (y h - y j) ^ 2) = Real.sqrt ((x h - x k) ^ 2 + (y h - y k) ^ 2)
  rw [heq]

/-- At most one point of any set `U` of candidates (not containing the current index `h`) is at
minimal distance from `P(h)`: the next step of the walk is uniquely determined. -/
theorem nearest_unique (hGS : GelfondSchneider) (h : ℕ) (U : Set ℕ) (hU : h ∉ U) (j k : ℕ)
    (hj : j ∈ U) (hk : k ∈ U)
    (hjm : ∀ m ∈ U, dist (pt h) (pt j) ≤ dist (pt h) (pt m))
    (hkm : ∀ m ∈ U, dist (pt h) (pt k) ≤ dist (pt h) (pt m)) : j = k := by
  by_contra hjk
  exact no_ties hGS h j k (fun e => hU (e ▸ hj)) (fun e => hU (e ▸ hk)) hjk
    (le_antisymm (hjm k hk) (hkm j hj))

#print axioms A396911.no_ties
#print axioms A396911.no_ties_coords
#print axioms A396911.nearest_unique
end A396911
