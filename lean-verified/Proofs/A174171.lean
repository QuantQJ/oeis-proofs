/-
OEIS A174171 (offset 0): "A generalized Chebyshev transform of the Motzkin numbers A001006."

Statement: the generating function is M(x/H)/H with H = 1 - 2*x^2, where M is the generating
function of the Motzkin numbers A001006.  (The entry prints the prefactor as 1/(1 - 2*x); the
statement proved here has 1/(1 - 2*x^2).)

Reading taken.  The name line does not determine the sequence without the formula under
correction, so the sequence is taken from the recurrence given in the entry:
  a(0) = a(1) = 1,  a(n) = a(n-1) + 2*a(n-2) + Sum_{k=0..n-2} a(k)*a(n-2-k)  (n >= 2),
and the Motzkin numbers from their defining recurrence
  M(0) = M(1) = 1,  M(n) = M(n-1) + Sum_{k=0..n-2} M(k)*M(n-2-k)  (n >= 2).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.A174169

open PowerSeries

namespace A174171

/-- A174171: with `a` given by the entry's recurrence and `M` the Motzkin numbers, the
generating function of `a` is `M(x/H)/H`, `H = 1 - 2*x^2` (`Hinv` is `1/H`). -/
theorem gf (a M : ℕ → ℤ)
    (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (ha : ∀ n, a (n + 2) = a (n + 1) + 2 * a n + ∑ k ∈ Finset.range (n + 1), a k * a (n - k))
    (hM0 : M 0 = 1) (hM1 : M 1 = 1)
    (hM : ∀ n, M (n + 2) = M (n + 1) + ∑ k ∈ Finset.range (n + 1), M k * M (n - k))
    (Hinv : ℤ⟦X⟧) (hH : (1 - 2 * X ^ 2) * Hinv = 1) :
    mk a = (mk M).subst (X * Hinv) * Hinv := by
  apply MotzkinTransform.gf_eq (-2) a M ⟨ha0, ha1, fun n => by rw [ha n]; ring⟩
    ⟨hM0, hM1, fun n => by rw [hM n]; ring⟩
  have e : (C (-2 : ℤ) : ℤ⟦X⟧) = -2 := by rw [map_neg, map_ofNat]
  rw [e]
  linear_combination hH

end A174171

#print axioms A174171.gf
