/-
OEIS A004123 (offset 1; "E.g.f. for sequence with offset 0: 1/(3-2*exp(x))").

Statement (conjecture of Peter Bala, Jul 08 2022, in the entry):
for every positive integer k the sequence a(n) mod k is eventually periodic with period
dividing phi(k); more generally the same holds for every integer sequence whose e.g.f. is
G(exp(x)-1) with G an integral power series.

Proved here, with lam(k) the exponent of (Z/kZ)^* (Carmichael function A002322):
* `OEISCommon.egf_periodic` (file C4Common.lean): if G has integer coefficients and
  a(n) = n! [x^n] G(exp(x)-1), then a(n + lam(k)) == a(n) (mod k) for all n >= A051903(k)
  (the largest exponent in the factorization of k); `lam_dvd_totient`: lam(k) | phi(k);
  `egf_periodic_totient`: a(n + phi(k)) == a(n) (mod k) for the same n.
* `A004123.periodic`, `A004123.periodic_totient`: the statement for A004123 itself, the
  sequence being defined by its e.g.f. 1/(3 - 2*exp(x)) = Sum_{n>=1} a(n) x^(n-1)/(n-1)!.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.C4Common

open PowerSeries OEISCommon

namespace A004123

/-- The ring homomorphism `G ↦ G(exp(x)-1)` from `ℤ⟦X⟧` to `ℚ⟦X⟧`. -/
noncomputable def comp : ℤ⟦X⟧ →+* ℚ⟦X⟧ :=
  (substAlgHom hasSubst_exp_sub_one).toRingHom.comp (map (Int.castRingHom ℚ))

theorem comp_apply (G : ℤ⟦X⟧) : comp G = (toQ G).subst (exp ℚ - 1) := by
  simp [comp, toQ, coe_substAlgHom]

theorem comp_X : comp X = exp ℚ - 1 := by
  simp [comp, substAlgHom_X]

/-- `G(x) = 1/(1 - 2x) = Sum 2^i x^i`. -/
def G : ℤ⟦X⟧ := mk fun i => 2 ^ i

theorem G_spec : (1 - 2 * X) * G = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  have h2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := by simp
  rw [h2, coeff_C_mul]
  cases n with
  | zero => simp [G]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp [G, coeff_mk, coeff_one, pow_succ]
    ring

theorem comp_G : (3 - 2 * exp ℚ) * comp G = 1 := by
  have h := congrArg comp G_spec
  rw [map_mul, map_sub, map_one, map_mul, comp_X, map_ofNat] at h
  rw [← h]
  ring

/-- A004123: if `F = 1/(3 - 2 exp(x))` and `a(n) = (n-1)! [x^(n-1)] F` for `n ≥ 1`, then
`a(n + lam k) ≡ a(n) (mod k)` for all `n ≥ 1` with `n - 1 ≥` every exponent in the prime
factorization of `k`. -/
theorem periodic (F : ℚ⟦X⟧) (hF : F * (3 - 2 * exp ℚ) = 1) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → (a n : ℚ) = ((n - 1).factorial : ℚ) * coeff (n - 1) F)
    (k : ℕ) [NeZero k] (n : ℕ) (hn1 : 1 ≤ n) (hn : ∀ p, k.factorization p ≤ n - 1) :
    a (n + lam k) ≡ a n [ZMOD k] := by
  have hFG : F = comp G := by
    calc F = F * ((3 - 2 * exp ℚ) * comp G) := by rw [comp_G, mul_one]
      _ = (F * (3 - 2 * exp ℚ)) * comp G := by ring
      _ = comp G := by rw [hF, one_mul]
  have hb : ∀ m, ((a (m + 1) : ℤ) : ℚ) =
      (m.factorial : ℚ) * coeff m ((toQ G).subst (exp ℚ - 1)) := by
    intro m
    rw [← comp_apply, ← hFG]
    simpa using ha (m + 1) (by omega)
  have h := egf_periodic G (fun m => a (m + 1)) hb k (n - 1) hn
  have e1 : n - 1 + lam k + 1 = n + lam k := by omega
  have e2 : n - 1 + 1 = n := by omega
  simpa only [e1, e2] using h

theorem periodic_totient (F : ℚ⟦X⟧) (hF : F * (3 - 2 * exp ℚ) = 1) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → (a n : ℚ) = ((n - 1).factorial : ℚ) * coeff (n - 1) F)
    (k : ℕ) [NeZero k] (n : ℕ) (hn1 : 1 ≤ n) (hn : ∀ p, k.factorization p ≤ n - 1) :
    a (n + Nat.totient k) ≡ a n [ZMOD k] := by
  obtain ⟨m, hm⟩ := lam_dvd_totient k
  rw [hm]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    have h := periodic F hF a ha k (n + lam k * m) (by omega)
      (fun p => le_trans (hn p) (by omega))
    have e : n + lam k * (m + 1) = n + lam k * m + lam k := by ring
    rw [e]
    exact h.trans ih

end A004123

#print axioms OEISCommon.egf_periodic
#print axioms OEISCommon.lam_dvd_totient
#print axioms A004123.periodic
#print axioms A004123.periodic_totient
