/-
The seven certificate instances, checked by kernel evaluation, and the resulting theorems.

Each instance is established by evaluating `instanceCheck` (file `CertificateCheck`) on the
matrix from the artifact with `decide +kernel`: the roundings of `10 ^ d * log p` are computed and
certified by integer interval arithmetic, and the unimodularity of `T` and the inequalities
between the leading principal minors of the Gram matrix are verified from triangular witnesses.

Main results:

* `certificateChain : CertificateChain`.
* `height_ceiling_of_vonKaenel` (Theorem 1): `VonKaenelBound` gives `k < 10 ^ 75` for every
  `k ∈ T(S139)`.
* `smooth139_completeness_of_vonKaenel_of_enumeration` (Theorem 3): the completeness statement
  from `VonKaenelBound` and `BoundedPellEnumeration`.
-/
import Smooth139.CertificateCheck
import Smooth139.CertificateData

namespace Smooth139

/-! ### Bit lengths of the successive values of `C` -/

lemma size_eq {m s : ℕ} (h1 : 2 ^ s ≤ m) (h2 : m < 2 ^ (s + 1)) : Nat.size m = s + 1 :=
  le_antisymm (Nat.size_le.mpr h2) (Nat.lt_size.mpr h1)

lemma size_pow_2244 : Nat.size (10 ^ 2244) = 7455 :=
  size_eq (by decide +kernel) (by decide +kernel)

lemma size_pow_1250 : Nat.size (10 ^ 1250) = 4153 :=
  size_eq (by decide +kernel) (by decide +kernel)

lemma size_pow_200 : Nat.size (10 ^ 200) = 665 :=
  size_eq (by decide +kernel) (by decide +kernel)

lemma size_pow_140 : Nat.size (10 ^ 140) = 466 :=
  size_eq (by decide +kernel) (by decide +kernel)

lemma size_pow_100 : Nat.size (10 ^ 100) = 333 :=
  size_eq (by decide +kernel) (by decide +kernel)

lemma size_pow_85 : Nat.size (10 ^ 85) = 283 :=
  size_eq (by decide +kernel) (by decide +kernel)

/-! ### The seven instances -/

set_option maxRecDepth 100000 in
theorem instanceCheck_2244 : instanceCheck (10 ^ 2244) 2400 L0 certT2244 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_1250 : instanceCheck (10 ^ 1250) 1400 7455 certT1250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_200 : instanceCheck (10 ^ 200) 300 4153 certT200 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_140 : instanceCheck (10 ^ 140) 200 665 certT140 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_100 : instanceCheck (10 ^ 100) 200 466 certT100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_85 : instanceCheck (10 ^ 85) 200 333 certT85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem instanceCheck_75 : instanceCheck (10 ^ 75) 200 283 certT75 = true := by
  decide +kernel

/-- The seven certificate instances hold. -/
theorem certificateChain : CertificateChain := by
  refine ⟨instanceCheck_sound instanceCheck_2244, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [size_pow_2244]; exact instanceCheck_sound instanceCheck_1250
  · rw [size_pow_1250]; exact instanceCheck_sound instanceCheck_200
  · rw [size_pow_200]; exact instanceCheck_sound instanceCheck_140
  · rw [size_pow_140]; exact instanceCheck_sound instanceCheck_100
  · rw [size_pow_100]; exact instanceCheck_sound instanceCheck_85
  · rw [size_pow_85]; exact instanceCheck_sound instanceCheck_75

/-! ### Consequences -/

/-- **Theorem 1 (height ceiling).**  From the height theorem alone, every `k ∈ T(S139)` satisfies
`k < 10 ^ 75`. -/
theorem height_ceiling_of_vonKaenel (hvK : VonKaenelBound) {k : ℕ}
    (hk : k ∈ smoothPairs S139) : k < 10 ^ 75 :=
  height_ceiling hvK certificateChain hk

/-- **Theorem 3 (139-smooth completeness)** from the height theorem and the bounded Pell
enumeration. -/
theorem smooth139_completeness_of_vonKaenel_of_enumeration (hvK : VonKaenelBound)
    (henum : BoundedPellEnumeration) :
    smoothPairs S139 = pellEnumeration S139 (10 ^ 75) ∧
      (smoothPairs S139).Finite ∧
      (smoothPairs S139).ncard = 63428 ∧
      IsGreatest (smoothPairs S139) maxPair139 :=
  smooth139_completeness hvK certificateChain henum

/-- Theorem 3 in elementary terms, from the height theorem and the bounded Pell enumeration. -/
theorem smooth139_completeness_elementary_of_vonKaenel_of_enumeration (hvK : VonKaenelBound)
    (henum : BoundedPellEnumeration) :
    {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139}.ncard = 63428 ∧
      IsGreatest {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 139) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 139} 124225935845233319439173 :=
  smooth139_completeness_elementary hvK certificateChain henum

end Smooth139

#print axioms Smooth139.certificateChain
#print axioms Smooth139.height_ceiling_of_vonKaenel
#print axioms Smooth139.smooth139_completeness_of_vonKaenel_of_enumeration
#print axioms Smooth139.smooth139_completeness_elementary_of_vonKaenel_of_enumeration
