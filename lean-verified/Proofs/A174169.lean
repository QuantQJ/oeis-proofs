/-
OEIS A174169 (offset 0): "A generalized Chebyshev transform of the Motzkin numbers A001006."

Statement: the generating function is M(x/H)/H with H = 1 + 3*x^2, where M is the generating
function of the Motzkin numbers A001006.  (The entry prints the prefactor as 1/(1 + 3*x); the
statement proved here has 1/(1 + 3*x^2).)

Reading taken.  The name line does not determine the sequence without the formula under
correction, so the sequence is taken from the recurrence given in the entry:
  a(0) = a(1) = 1,  a(n) = a(n-1) - 3*a(n-2) + Sum_{k=0..n-2} a(k)*a(n-2-k)  (n >= 2),
and the Motzkin numbers from their defining recurrence
  M(0) = M(1) = 1,  M(n) = M(n-1) + Sum_{k=0..n-2} M(k)*M(n-2-k)  (n >= 2).

`MotzkinTransform.gf_eq` is the statement for a general integer parameter c
(H = 1 + c*x^2, recurrence a(n) = a(n-1) - c*a(n-2) + Sum ...); `A174169.gf` is the case c = 3.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

open PowerSeries

namespace MotzkinTransform

/-- The recurrence with parameter `c`. -/
def Rec (c : ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ a 1 = 1 ∧
    ∀ n, a (n + 2) = a (n + 1) - c * a n + ∑ k ∈ Finset.range (n + 1), a k * a (n - k)

/-- The functional equation of the generating function. -/
theorem functional_eq (c : ℤ) (a : ℕ → ℤ) (ha : Rec c a) :
    (1 - X + C c * X ^ 2) * mk a = 1 + X ^ 2 * (mk a) ^ 2 := by
  obtain ⟨h0, h1, hrec⟩ := ha
  have e : (1 - X + C c * X ^ 2) * mk a = mk a - X * mk a + C c * (X ^ 2 * mk a) := by ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp [h0]
  · have : coeff (0 + 1) (X * mk a) = coeff 0 (mk a) := coeff_succ_X_mul 0 _
    simp only [zero_add] at this
    simp [coeff_X_pow_mul', this, h0, h1, coeff_one]
  · have hx : coeff (n + 1 + 1) (X * mk a) = coeff (n + 1) (mk a) := coeff_succ_X_mul _ _
    have hsq : coeff n ((mk a) ^ 2) = ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by
      rw [pow_two, coeff_mul]
      simp only [coeff_mk]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j) n
    simp only [map_add, map_sub, hx, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one]
    rw [if_pos (by omega), if_neg (by omega)]
    have e2 : n + 1 + 1 - 2 = n := by omega
    rw [e2, if_pos (by omega), hsq, hrec n]
    ring

/-- The functional equation has at most one solution. -/
theorem unique_solution (c : ℤ) (F G : ℤ⟦X⟧)
    (hF : (1 - X + C c * X ^ 2) * F = 1 + X ^ 2 * F ^ 2)
    (hG : (1 - X + C c * X ^ 2) * G = 1 + X ^ 2 * G ^ 2) : F = G := by
  have h : (F - G) * ((1 - X + C c * X ^ 2) - X ^ 2 * (F + G)) = 0 := by
    linear_combination hF - hG
  have hu : IsUnit ((1 - X + C c * X ^ 2) - X ^ 2 * (F + G)) := by
    rw [isUnit_iff_constantCoeff]
    simp
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp h)

/-- If `a` satisfies the recurrence with parameter `c`, `M` the Motzkin recurrence, and
`Hinv` is the inverse of `H = 1 + c*x^2`, then the generating function of `a` is
`M(x/H)/H`. -/
theorem gf_eq (c : ℤ) (a M : ℕ → ℤ) (ha : Rec c a) (hM : Rec 0 M) (Hinv : ℤ⟦X⟧)
    (hH : (1 + C c * X ^ 2) * Hinv = 1) :
    mk a = (mk M).subst (X * Hinv) * Hinv := by
  have hs : HasSubst (X * Hinv) := HasSubst.of_constantCoeff_zero' (by simp)
  have hMeq := functional_eq 0 M hM
  have hm := congrArg (substAlgHom hs) hMeq
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_zero, zero_mul, add_zero,
    substAlgHom_X] at hm
  rw [coe_substAlgHom] at hm
  set m := (mk M).subst (X * Hinv) with hmdef
  apply unique_solution c _ _ (functional_eq c a ha)
  linear_combination hm + m * hH

end MotzkinTransform

namespace A174169

/-- A174169: with `a` given by the entry's recurrence and `M` the Motzkin numbers, the
generating function of `a` is `M(x/H)/H`, `H = 1 + 3*x^2` (`Hinv` is `1/H`). -/
theorem gf (a M : ℕ → ℤ)
    (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (ha : ∀ n, a (n + 2) = a (n + 1) - 3 * a n + ∑ k ∈ Finset.range (n + 1), a k * a (n - k))
    (hM0 : M 0 = 1) (hM1 : M 1 = 1)
    (hM : ∀ n, M (n + 2) = M (n + 1) + ∑ k ∈ Finset.range (n + 1), M k * M (n - k))
    (Hinv : ℤ⟦X⟧) (hH : (1 + 3 * X ^ 2) * Hinv = 1) :
    mk a = (mk M).subst (X * Hinv) * Hinv := by
  apply MotzkinTransform.gf_eq 3 a M ⟨ha0, ha1, ha⟩ ⟨hM0, hM1, fun n => by rw [hM n]; ring⟩
  rw [← hH]
  congr 2

end A174169

#print axioms MotzkinTransform.gf_eq
#print axioms A174169.gf
