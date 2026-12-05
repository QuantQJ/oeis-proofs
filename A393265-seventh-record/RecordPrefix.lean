import Mathlib

namespace LeastTotientRecord

theorem replacement_forces_shared_factor {n m r : ℕ} (hr : 0 < r)
    (hm : m < n) (hφ : Nat.totient m = Nat.totient n) (hn : n.Coprime r)
    (hleast : ∀ v, Nat.totient v = Nat.totient (n*r) → n*r ≤ v) :
    ¬ m.Coprime r := by
  intro hcop
  have hsame : Nat.totient (m*r) = Nat.totient (n*r) := by
    rw [Nat.totient_mul hcop, Nat.totient_mul hn, hφ]
  exact (Nat.not_lt_of_ge (hleast _ hsame)) (Nat.mul_lt_mul_of_pos_right hm hr)

theorem residual_ratio_bound {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    {c t B : ℚ} {b : ℕ} (hc : 0 ≤ c) (ht : 1 ≤ t) (hcount : s.card ≤ b)
    (hpos : ∀ i ∈ s, 0 ≤ f i) (hfactor : ∀ i ∈ s, f i ≤ t) (hcut : c*t^b ≤ B) :
    c * ∏ i ∈ s, f i ≤ B := by
  apply le_trans _ hcut
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    (∏ i ∈ s, f i) ≤ ∏ _i ∈ s, t := Finset.prod_le_prod₀ hpos hfactor
    _ = t^s.card := by simp
    _ ≤ t^b := pow_le_pow_right₀ ht hcount

end LeastTotientRecord
#print axioms LeastTotientRecord.replacement_forces_shared_factor
#print axioms LeastTotientRecord.residual_ratio_bound
