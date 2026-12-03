import Mathlib

/-!
OEIS A069187: numbers k with core(k) = ⌈√k⌉, where core is the squarefree part.

`c = core(k)` means `c` is squarefree and `k = c * s^2`; `c = ⌈√k⌉` means `(c-1)^2 < k ≤ c^2`.
Theorem (conjectured by R. Stephan, 2004): then `k = 1` or `k = s^2 * (s^2 + 1)` with `c = s^2 + 1`.
The converse direction is `A069187.converse`.
-/
namespace A069187

theorem forward (k c s : ℕ) (hc : Squarefree c) (hk : k = c * s ^ 2)
    (hlo : (c - 1) ^ 2 < k) (hhi : k ≤ c ^ 2) :
    k = 1 ∨ (c = s ^ 2 + 1 ∧ k = s ^ 2 * (s ^ 2 + 1)) := by
  subst hk
  rcases Nat.lt_or_ge c 2 with h | h
  · -- c = 0 or c = 1
    interval_cases c
    · simp at hlo
    · left
      have h1 : s ^ 2 ≤ 1 := by simpa using hhi
      have h2 : 0 < s ^ 2 := by simpa using hlo
      have : s ^ 2 = 1 := by omega
      simp [this]
  · right
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
    have hle : s ^ 2 ≤ d + 2 := by
      have : (d + 2) * s ^ 2 ≤ (d + 2) * (d + 2) := by simpa [sq] using hhi
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hge : d + 1 ≤ s ^ 2 := by
      by_contra hcon
      have hs : s ^ 2 ≤ d := by omega
      have h1 : (d + 2) * s ^ 2 ≤ (d + 2) * d := Nat.mul_le_mul_left _ hs
      have h2 : (d + 2 - 1) ^ 2 = (d + 1) ^ 2 := by congr 1
      rw [h2] at hlo
      nlinarith
    have hne : s ^ 2 ≠ d + 2 := by
      intro heq
      have hdiv : s * s ∣ d + 2 := ⟨1, by rw [← heq]; ring⟩
      have hu : IsUnit s := hc s hdiv
      have : s = 1 := Nat.isUnit_iff.mp hu
      subst this
      simp at heq
    have hs : s ^ 2 = d + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [hs]; ring

theorem converse (s : ℕ) (hs : 0 < s) :
    (s ^ 2 + 1 - 1) ^ 2 < (s ^ 2 + 1) * s ^ 2 ∧ (s ^ 2 + 1) * s ^ 2 ≤ (s ^ 2 + 1) ^ 2 := by
  have h : 0 < s ^ 2 := by positivity
  constructor
  · simp only [Nat.add_sub_cancel]; nlinarith
  · nlinarith

end A069187

#print axioms A069187.forward
#print axioms A069187.converse
