/-
OEIS A301921 (offset 0): expansion of the e.g.f.
1/(1 - (exp(x)-1)/(1 - (exp(x)-1)^2/(1 - (exp(x)-1)^3/(1 - ...)))), a continued fraction.

Statement (conjecture of Peter Bala, Aug 19 2025, in the entry): for every positive integer k
the sequence a(n) mod k is eventually periodic with period dividing phi(k).

The infinite continued fraction is read as the coefficientwise limit of its convergents
`cfQ v d 1` (d levels, the innermost denominator being 1), with v = exp(x)-1.
Proved here, with lam(k) the exponent of (Z/kZ)^* (Carmichael function A002322, a divisor of
phi(k) by `OEISCommon.lam_dvd_totient`):
* `A301921.exists_limit`: the limit exists (the coefficient of x^n is the same for all
  convergents with d >= n levels) and n! times it is an integer a(n);
* `A301921.periodic`: a(n + lam(k)) == a(n) (mod k) for all n >= A051903(k);
* `A301921.periodic_totient`: a(n + phi(k)) == a(n) (mod k) for the same n.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.A004123

open PowerSeries OEISCommon

namespace A301921

/-- Convergents over `ℚ`: `cfQ v d m = 1/(1 - v^m/(1 - v^(m+1)/( ... /(1 - v^(m+d-1)))))`. -/
noncomputable def cfQ (v : ℚ⟦X⟧) : ℕ → ℕ → ℚ⟦X⟧
  | 0, _ => 1
  | d + 1, m => (1 - v ^ m * cfQ v d (m + 1))⁻¹

/-- The same convergents in the variable `x`, over `ℤ`. -/
noncomputable def cfZ : ℕ → ℕ → ℤ⟦X⟧
  | 0, _ => 1
  | d + 1, m => invOfUnit (1 - X ^ m * cfZ d (m + 1)) 1

theorem cfZ_spec (d m : ℕ) (hm : 1 ≤ m) :
    (1 - X ^ m * cfZ d (m + 1)) * cfZ (d + 1) m = 1 := by
  rw [cfZ]
  apply mul_invOfUnit
  have : (X : ℤ⟦X⟧) ^ m = X * X ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  simp [this]

theorem comp_cfZ (d m : ℕ) (hm : 1 ≤ m) :
    A004123.comp (cfZ d m) = cfQ (exp ℚ - 1) d m := by
  induction d generalizing m with
  | zero => simp [cfZ, cfQ]
  | succ d ih =>
    have h := congrArg A004123.comp (cfZ_spec d m hm)
    rw [map_mul, map_sub, map_one, map_mul, map_pow, A004123.comp_X, ih (m + 1) (by omega)] at h
    rw [cfQ]
    rw [mul_comm] at h
    refine (eq_inv_iff_mul_eq_one ?_).mpr h
    have : (exp ℚ - 1) ^ m = (exp ℚ - 1) * (exp ℚ - 1) ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    simp [this]

/-- Consecutive convergents agree up to `x^d`. -/
theorem X_pow_dvd_cfZ_sub (d m : ℕ) (hm : 1 ≤ m) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ cfZ (d + 1) m - cfZ d m := by
  induction d generalizing m with
  | zero =>
    have h := cfZ_spec 0 m hm
    simp only [cfZ, mul_one] at h ⊢
    have e : invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1 - 1 = X ^ m * invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1 := by
      linear_combination h
    rw [e]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  | succ d ih =>
    have hA := cfZ_spec (d + 1) m hm
    have hB := cfZ_spec d m hm
    obtain ⟨c, hc⟩ := ih (m + 1) (by omega)
    have e : cfZ (d + 2) m - cfZ (d + 1) m =
        cfZ (d + 2) m * cfZ (d + 1) m * (X ^ m * (cfZ (d + 1) (m + 1) - cfZ d (m + 1))) := by
      linear_combination (cfZ (d + 1) m) * hA - (cfZ (d + 2) m) * hB
    rw [e, hc]
    have : (X : ℤ⟦X⟧) ^ m = X ^ 1 * X ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    refine ⟨cfZ (d + 2) m * cfZ (d + 1) m * X ^ (m - 1) * c, ?_⟩
    ring

theorem coeff_cfZ_stable (n d : ℕ) (hd : n ≤ d) (i : ℕ) (hi : i ≤ n) :
    coeff i (cfZ d 1) = coeff i (cfZ n 1) := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have h := (X_pow_dvd_iff.mp (X_pow_dvd_cfZ_sub d 1 le_rfl)) i (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [h, ih]

/-- `a(n) = Sum_{i=0..n} g_n(i) * D i n`, where `g_n(i)` is the coefficient of `x^i` in the
convergent with `n` levels. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), coeff i (cfZ n 1) * D i n

/-- `n! [x^n]` of every convergent with at least `n` levels equals the integer `a n`. -/
theorem a_spec (n d : ℕ) (hd : n ≤ d) :
    (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1) := by
  rw [← comp_cfZ d 1 le_rfl, A004123.comp_apply, egf_coeff (cfZ d 1) n n le_rfl, a]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_cfZ_stable n d hd i (by have := Finset.mem_range.mp hi; omega)]

/-- The e.g.f. of A301921 exists as the limit of the convergents and has integer
coefficients `a(n)` (times `1/n!`). -/
theorem exists_limit : ∃ a : ℕ → ℤ, ∀ n, ∃ d0, ∀ d, d0 ≤ d →
    (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1) :=
  ⟨a, fun n => ⟨n, fun d hd => a_spec n d hd⟩⟩

/-- A301921: let `a(n)` be `n!` times the coefficient of `x^n` in the continued fraction
(the eventual value of this coefficient in the convergents). Then
`a(n + lam k) ≡ a(n) (mod k)` for all `n` at least every exponent in the prime
factorization of `k`. -/
theorem periodic (a : ℕ → ℤ)
    (ha : ∀ n, ∃ d0, ∀ d, d0 ≤ d →
      (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) :
    a (n + lam k) ≡ a n [ZMOD k] := by
  have hall : ∀ m, a m = A301921.a m := by
    intro m
    obtain ⟨d0, hd0⟩ := ha m
    have h1 := hd0 (max d0 m) (le_max_left _ _)
    have h2 := a_spec m (max d0 m) (le_max_right _ _)
    exact_mod_cast h1.trans h2.symm
  rw [hall, hall]
  -- use the convergent with `n + lam k` levels for both indices
  set N := n + lam k with hN
  have hb : ∀ m, ((∑ i ∈ Finset.range (m + 1), coeff i (cfZ N 1) * D i m : ℤ) : ℚ) =
      (m.factorial : ℚ) * coeff m ((toQ (cfZ N 1)).subst (exp ℚ - 1)) :=
    fun m => (egf_coeff (cfZ N 1) m m le_rfl).symm
  have h := egf_periodic (cfZ N 1)
    (fun m => ∑ i ∈ Finset.range (m + 1), coeff i (cfZ N 1) * D i m) hb k n hn
  have e1 : A301921.a N = ∑ i ∈ Finset.range (N + 1), coeff i (cfZ N 1) * D i N := rfl
  have e2 : A301921.a n = ∑ i ∈ Finset.range (n + 1), coeff i (cfZ N 1) * D i n := by
    rw [A301921.a]
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_cfZ_stable n N (by omega) i (by have := Finset.mem_range.mp hi; omega)]
  rw [e1, e2]
  exact h

theorem periodic_totient (a : ℕ → ℤ)
    (ha : ∀ n, ∃ d0, ∀ d, d0 ≤ d →
      (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) :
    a (n + Nat.totient k) ≡ a n [ZMOD k] := by
  obtain ⟨m, hm⟩ := lam_dvd_totient k
  rw [hm]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    have h := periodic a ha k (n + lam k * m) (fun p => le_trans (hn p) (by omega))
    have e : n + lam k * (m + 1) = n + lam k * m + lam k := by ring
    rw [e]
    exact h.trans ih

end A301921

#print axioms A301921.exists_limit
#print axioms A301921.periodic
#print axioms A301921.periodic_totient
