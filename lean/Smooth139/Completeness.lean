/-
Completeness of the list of consecutive 139-smooth numbers, from three named inputs.

This file assembles Theorems 1 and 3 of "Unconditional Completeness Certificates for Consecutive
Smooth Numbers" (Zenodo record 24842341) from

* `VonKaenelBound`: Corollary 7.2 of R. von Känel, "Modularity and integral points on moduli
  schemes" (arXiv:1310.7263v2), for the set `S139` of primes up to 139;
* `CertificateChain`: the seven certificate instances of Section 3, in the integer form of
  `Smooth139.IsCertificate`;
* `BoundedPellEnumeration`: the count and the maximum of the bounded Pell enumeration
  `pellEnumeration S139 (10 ^ 75)` of Proposition 2.

Main results:

* `logb_succ_le_L0`: `VonKaenelBound` gives `log₂ (k + 1) ≤ L0` for every `k ∈ T(S139)`, where
  `L0 = 3 N b ^ 2 + 130`, `N = 2 ^ 7 ∏ p`, `b = 135` (equations (1)-(2)).
* `height_ceiling` (Theorem 1): `VonKaenelBound` and `CertificateChain` give `k < 10 ^ 75`.
* `smooth139_completeness` (Theorem 3): with `BoundedPellEnumeration` in addition, `T(S139)` is the
  enumerated set, it has exactly 63428 elements, and its largest element is
  124225935845233319439173.
* `smooth139_completeness_elementary`: the same count and maximum for the set of positive `k`
  such that neither `k` nor `k + 1` has a prime divisor greater than 139.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Smooth139.PellReduction
import Smooth139.CertificateLemma

namespace Smooth139

open Finset

/-! ### The primes up to 139 -/

/-- The 34 primes up to 139, in increasing order. -/
def primeList139 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139]

/-- The `i`-th prime, `i < 34`. -/
def prime139 (i : Fin 34) : ℕ := primeList139[i.val]'(by have := i.isLt; simp [primeList139])

/-- `S139`: the set of primes up to 139. -/
def S139 : Finset ℕ := Finset.univ.image prime139

lemma prime139_prime : ∀ i, (prime139 i).Prime := by
  intro i
  fin_cases i <;> norm_num [prime139, primeList139]

lemma prime139_injective : Function.Injective prime139 := by decide

set_option maxRecDepth 100000 in
lemma S139_eq_primesBelow : S139 = Nat.primesBelow 140 := by decide +kernel

lemma mem_S139 {q : ℕ} : q ∈ S139 ↔ q.Prime ∧ q ≤ 139 := by
  rw [S139_eq_primesBelow, Nat.mem_primesBelow]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by first | assumption | omega, by first | assumption | omega⟩

lemma two_mem_S139 : 2 ∈ S139 := by decide

/-- `T(S139)` in elementary terms: `k > 0` and neither `k` nor `k + 1` has a prime divisor
greater than 139. -/
lemma mem_smoothPairs_S139 {k : ℕ} :
    k ∈ smoothPairs S139 ↔
      0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧ ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139 := by
  constructor
  · intro hk
    refine ⟨pos_of_mem_smoothPairs hk, fun q hq hqk => ?_, fun q hq hqk => ?_⟩
    · exact (mem_S139.mp (mem_of_prime_dvd_factoredNumbers hk.1 hq hqk)).2
    · exact (mem_S139.mp (mem_of_prime_dvd_factoredNumbers hk.2 hq hqk)).2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨Nat.mem_factoredNumbers'.mpr fun q hq hqk => mem_S139.mpr ⟨hq, h1 q hq hqk⟩,
      Nat.mem_factoredNumbers'.mpr fun q hq hqk => mem_S139.mpr ⟨hq, h2 q hq hqk⟩⟩

/-! ### The published height theorem -/

/-- `x` is an `S`-unit of `ℚ`: a nonzero rational whose numerator and denominator have all their
prime factors in `S`. -/
def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ x.num.natAbs ∈ Nat.factoredNumbers S ∧ x.den ∈ Nat.factoredNumbers S

lemma one_mem_factoredNumbers (S : Finset ℕ) : 1 ∈ Nat.factoredNumbers S :=
  Nat.mem_factoredNumbers'.mpr fun _ hp h => absurd (Nat.dvd_one.mp h) hp.ne_one

/-- `n_S = 2 ^ 7 * ∏_{p ∈ S} p`. -/
def nS (S : Finset ℕ) : ℕ := 2 ^ 7 * ∏ p ∈ S, p

/-- The statement of Corollary 7.2 of von Känel (arXiv:1310.7263v2) for a finite set `S` of
primes: every solution of the `S`-unit equation `x + y = 1` satisfies
`h(x), h(y) ≤ (3/2) n_S (log n_S) ^ 2 + 65`, where `h` is the absolute logarithmic Weil height
and `n_S = 2 ^ 7 ∏_{p ∈ S} p`. -/
def VonKaenelBoundFor (S : Finset ℕ) : Prop :=
  ∀ x y : ℚ, IsSUnit S x → IsSUnit S y → x + y = 1 →
    Height.logHeight₁ x ≤ 3 / 2 * (nS S : ℝ) * Real.log (nS S) ^ 2 + 65 ∧
      Height.logHeight₁ y ≤ 3 / 2 * (nS S : ℝ) * Real.log (nS S) ^ 2 + 65

/-- Corollary 7.2 of von Känel for the primes up to 139. -/
def VonKaenelBound : Prop := VonKaenelBoundFor S139

/-- Inequality (1): the height theorem applied to `x = -k`, `y = k + 1`. -/
theorem log_succ_le_of_vonKaenel {S : Finset ℕ} (h : VonKaenelBoundFor S) {k : ℕ}
    (hk : k ∈ smoothPairs S) :
    Real.log ((k : ℝ) + 1) ≤ 3 / 2 * (nS S : ℝ) * Real.log (nS S) ^ 2 + 65 := by
  have hpos := pos_of_mem_smoothPairs hk
  have hx : IsSUnit S (-(k : ℚ)) := by
    refine ⟨by simpa using hpos.ne', ?_, ?_⟩
    · simpa using hk.1
    · simpa using one_mem_factoredNumbers S
  have hy : IsSUnit S ((k + 1 : ℕ) : ℚ) := by
    refine ⟨by positivity, ?_, ?_⟩
    · rw [Rat.num_natCast, Int.natAbs_natCast]
      exact hk.2
    · rw [Rat.den_natCast]
      exact one_mem_factoredNumbers S
  have hsum : -(k : ℚ) + ((k + 1 : ℕ) : ℚ) = 1 := by push_cast; ring
  have := (h _ _ hx hy hsum).2
  rw [Rat.logHeight₁_natCast] at this
  simpa using this

/-! ### The starting bound `L0` -/

/-- `N = 2 ^ 7 * ∏_{p ≤ 139} p`. -/
def N139 : ℕ := 1281874771276696328641181840851192327342890835609655435520

set_option maxRecDepth 100000 in
lemma nS_S139 : nS S139 = N139 := by decide +kernel

/-- The starting bound (2): `L0 = 3 N b ^ 2 + 130` with `b = 135`. -/
def L0 : ℕ := 3 * N139 * 135 ^ 2 + 130

lemma L0_eq : L0 = 70086503119553371768456617148538940497472556436957910937056130 := by
  decide +kernel

/-- `b = 135` satisfies `8 ^ b > 3 ^ b * N`. -/
lemma N139_lt : 3 ^ 135 * N139 < 8 ^ 135 := by norm_num [N139]

lemma log_N139_lt : Real.log (N139 : ℝ) < 135 := by
  have hNpos : (0 : ℝ) < (N139 : ℝ) := by norm_num [N139]
  rw [Real.log_lt_iff_lt_exp hNpos]
  have h1 : (N139 : ℝ) < (8 / 3 : ℝ) ^ 135 := by
    have h : ((3 ^ 135 * N139 : ℕ) : ℝ) < ((8 ^ 135 : ℕ) : ℝ) := by exact_mod_cast N139_lt
    push_cast at h
    rw [div_pow, lt_div_iff₀ (by positivity)]
    linarith
  have h2 : (8 / 3 : ℝ) ^ 135 < Real.exp 1 ^ 135 := by
    apply pow_lt_pow_left₀ _ (by norm_num) (by norm_num)
    have := Real.exp_one_gt_d9
    linarith
  have h3 : Real.exp 1 ^ 135 = Real.exp 135 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith

/-- Equations (1)-(2): the height theorem gives `log₂ (k + 1) ≤ L0`. -/
theorem logb_succ_le_L0 (h : VonKaenelBound) {k : ℕ} (hk : k ∈ smoothPairs S139) :
    Real.logb 2 ((k : ℝ) + 1) ≤ (L0 : ℕ) := by
  have h1 := log_succ_le_of_vonKaenel h hk
  rw [nS_S139] at h1
  have hN1 : (1 : ℝ) ≤ (N139 : ℝ) := by norm_num [N139]
  have hlog0 : 0 ≤ Real.log (N139 : ℝ) := Real.log_nonneg hN1
  have hlogsq : Real.log (N139 : ℝ) ^ 2 ≤ 135 ^ 2 :=
    pow_le_pow_left₀ hlog0 log_N139_lt.le 2
  have h2 : Real.log ((k : ℝ) + 1) ≤ 3 / 2 * (N139 : ℝ) * 135 ^ 2 + 65 := by
    have : 3 / 2 * (N139 : ℝ) * Real.log (N139 : ℝ) ^ 2 ≤ 3 / 2 * (N139 : ℝ) * 135 ^ 2 :=
      mul_le_mul_of_nonneg_left hlogsq (by positivity)
    linarith
  have hk0 : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h3 : Real.logb 2 ((k : ℝ) + 1) ≤ 2 * Real.log ((k : ℝ) + 1) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ((L0 : ℕ) : ℝ) = 3 * (N139 : ℝ) * 135 ^ 2 + 130 := by
    unfold L0; push_cast; ring
  rw [h4]
  linarith

/-! ### The certificate chain -/

/-- The weight `w_p = ⌊8 log₂ p⌋ = ⌊log₂ (p ^ 8)⌋`. -/
def weight (p : ℕ) : ℕ := Nat.log 2 (p ^ 8)

lemma two_pow_weight_le {p : ℕ} (hp : p ≠ 0) : 2 ^ weight p ≤ p ^ 8 :=
  Nat.pow_log_le_self 2 (pow_ne_zero 8 hp)

/-- One certificate instance for the primes up to 139: integers `a i` with
`|a i - C log p_i| ≤ 1/2` and a matrix `T` satisfying the integer certificate conditions for
`Q(L)`. -/
def CertificateInstance (C L : ℕ) : Prop :=
  ∃ (a : Fin 34 → ℤ) (T : Matrix (Fin 34) (Fin 34) ℤ),
    (∀ i, |(a i : ℝ) - C * Real.log (prime139 i)| ≤ 1 / 2) ∧
      IsCertificate (fun i => (weight (prime139 i) : ℤ)) a (Qbound L) T

/-- The seven certificate instances of Theorem 1, with `C = 10 ^ d` for
`d = 2244, 1250, 200, 140, 100, 85, 75`; each incoming bound after the first is the bit length
of the preceding `C`. -/
def CertificateChain : Prop :=
  CertificateInstance (10 ^ 2244) L0 ∧
  CertificateInstance (10 ^ 1250) (Nat.size (10 ^ 2244)) ∧
  CertificateInstance (10 ^ 200) (Nat.size (10 ^ 1250)) ∧
  CertificateInstance (10 ^ 140) (Nat.size (10 ^ 200)) ∧
  CertificateInstance (10 ^ 100) (Nat.size (10 ^ 140)) ∧
  CertificateInstance (10 ^ 85) (Nat.size (10 ^ 100)) ∧
  CertificateInstance (10 ^ 75) (Nat.size (10 ^ 85))

/-- One step of the chain: a certificate instance turns `log₂ (k + 1) ≤ L` into `k < C`. -/
theorem lt_of_certificateInstance {C L : ℕ} (h : CertificateInstance C L) {k : ℕ}
    (hk : k ∈ smoothPairs S139) (hL : Real.logb 2 ((k : ℝ) + 1) ≤ L) : k < C := by
  obtain ⟨a, T, ha, cert⟩ := h
  exact certificate_lemma prime139 prime139_prime prime139_injective
    (fun i => weight (prime139 i)) a C L (fun i => two_pow_weight_le (prime139_prime i).ne_zero)
    ha T cert hk hL

/-- **Theorem 1 (height ceiling).**  From the height theorem and the certificate chain, every
`k ∈ T(S139)` satisfies `k < 10 ^ 75`. -/
theorem height_ceiling (hvK : VonKaenelBound) (hcert : CertificateChain) {k : ℕ}
    (hk : k ∈ smoothPairs S139) : k < 10 ^ 75 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcert
  have h1 := lt_of_certificateInstance c1 hk (logb_succ_le_L0 hvK hk)
  have h2 := lt_of_certificateInstance c2 hk (logb_two_succ_le_size h1)
  have h3 := lt_of_certificateInstance c3 hk (logb_two_succ_le_size h2)
  have h4 := lt_of_certificateInstance c4 hk (logb_two_succ_le_size h3)
  have h5 := lt_of_certificateInstance c5 hk (logb_two_succ_le_size h4)
  have h6 := lt_of_certificateInstance c6 hk (logb_two_succ_le_size h5)
  exact lt_of_certificateInstance c7 hk (logb_two_succ_le_size h6)

/-! ### The bounded enumeration and the completeness theorem -/

/-- The largest lower neighbour in the published list. -/
def maxPair139 : ℕ := 124225935845233319439173

/-- The outcome of the bounded Pell enumeration of Proposition 2 at `C = 10 ^ 75` for the primes
up to 139: it retains exactly 63428 values of `k`, the largest being `maxPair139`. -/
def BoundedPellEnumeration : Prop :=
  (pellEnumeration S139 (10 ^ 75)).ncard = 63428 ∧
    IsGreatest (pellEnumeration S139 (10 ^ 75)) maxPair139

/-- **Theorem 3 (139-smooth completeness).**  From the height theorem, the certificate chain and
the bounded Pell enumeration: `T(S139)` is the enumerated set, it is finite with exactly 63428
elements, and its largest element is 124225935845233319439173. -/
theorem smooth139_completeness (hvK : VonKaenelBound) (hcert : CertificateChain)
    (henum : BoundedPellEnumeration) :
    smoothPairs S139 = pellEnumeration S139 (10 ^ 75) ∧
      (smoothPairs S139).Finite ∧
      (smoothPairs S139).ncard = 63428 ∧
      IsGreatest (smoothPairs S139) maxPair139 := by
  have hT : smoothPairs S139 = pellEnumeration S139 (10 ^ 75) := by
    rw [bounded_exhaustion two_mem_S139]
    ext k
    exact ⟨fun hk => ⟨hk, height_ceiling hvK hcert hk⟩, fun hk => hk.1⟩
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [hT]
    exact Set.finite_of_ncard_ne_zero (by rw [henum.1]; norm_num)
  · rw [hT]; exact henum.1
  · rw [hT]; exact henum.2

/-- Theorem 3 in elementary terms: there are exactly 63428 positive integers `k` such that `k`
and `k + 1` have no prime divisor greater than 139, and the largest is
124225935845233319439173. -/
theorem smooth139_completeness_elementary (hvK : VonKaenelBound) (hcert : CertificateChain)
    (henum : BoundedPellEnumeration) :
    {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139}.ncard = 63428 ∧
      IsGreatest {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139} 124225935845233319439173 := by
  have hset : {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧
      ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139} = smoothPairs S139 := by
    ext k
    exact mem_smoothPairs_S139.symm
  rw [hset]
  obtain ⟨-, -, h3, h4⟩ := smooth139_completeness hvK hcert henum
  exact ⟨h3, h4⟩

end Smooth139

#print axioms Smooth139.logb_succ_le_L0
#print axioms Smooth139.height_ceiling
#print axioms Smooth139.smooth139_completeness
#print axioms Smooth139.smooth139_completeness_elementary
