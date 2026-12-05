/-
OEIS A394725: "Numbers k such that the sum of its proper divisors, each to some
power greater than zero, is equal to 2*k."

The entry asks: "Is this equal to the numbers that have such an exponent
configuration for k^2 instead of 2*k?  Looks like the terms for k^2 are a
subsequence."

Statement proved here: the two conditions are incomparable.
* 22 has a choice of positive exponents on its proper divisors with sum 2*22 = 44,
  and no choice with sum 22^2 = 484.
* 80 has a choice of positive exponents on its proper divisors with sum 80^2 = 6400,
  and no choice with sum 2*80 = 160.
So 22 is a term of A394725 but not of the k^2 variant, and 80 is a term of the k^2
variant but not of A394725.

Definition used (the name line of the entry): `Rep k T` says that there is an
assignment `e` of an exponent `e d > 0` to every proper divisor `d` of `k` such that
the sum of `d ^ e d` over the proper divisors of `k` equals `T`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A394725

/-- The sum of the proper divisors of `k`, each raised to some power greater than
zero, can be made equal to `T`. -/
def Rep (k T : ℕ) : Prop :=
  ∃ e : ℕ → ℕ, (∀ d ∈ k.properDivisors, 0 < e d) ∧
    ∑ d ∈ k.properDivisors, d ^ e d = T

/-- The entry's condition: target `2*k`. -/
def IsTerm (k : ℕ) : Prop := Rep k (2 * k)

/-- The variant asked about in the entry: target `k^2`. -/
def IsSquareTerm (k : ℕ) : Prop := Rep k (k ^ 2)

theorem properDivisors_22 : Nat.properDivisors 22 = {1, 2, 11} := by decide

theorem properDivisors_80 :
    Nat.properDivisors 80 = {1, 2, 4, 5, 8, 10, 16, 20, 40} := by decide

/-- 22 = 1 + 2^5 + 11 - 22, i.e. 1 + 2^5 + 11 = 44. -/
theorem rep_22_44 : Rep 22 44 := by
  refine ⟨fun d => if d = 2 then 5 else 1, ?_, ?_⟩
  · intro d _
    by_cases h : d = 2 <;> simp [h]
  · rw [properDivisors_22]
    decide

/-- No choice of positive exponents on 1, 2, 11 gives 484. -/
theorem not_rep_22_484 : ¬ Rep 22 484 := by
  rintro ⟨e, hpos, hsum⟩
  rw [properDivisors_22] at hpos hsum
  have h2 : 0 < e 2 := hpos 2 (by decide)
  have h11 : 0 < e 11 := hpos 11 (by decide)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, one_pow] at hsum
  -- 1 + (2 ^ e 2 + 11 ^ e 11) = 484
  have p2 : 0 < 2 ^ e 2 := by positivity
  have p11 : 0 < 11 ^ e 11 := by positivity
  have hb : e 11 < 3 := by
    by_contra hcon
    have : 11 ^ 3 ≤ 11 ^ e 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have ha : e 2 < 9 := by
    by_contra hcon
    have : 2 ^ 9 ≤ 2 ^ e 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  generalize e 2 = a at *
  generalize e 11 = b at *
  interval_cases b <;> interval_cases a <;> omega

/-- 1 + 2^8 + 4^2 + 5 + 8^4 + 10 + 16 + 20^2 + 40^2 = 6400. -/
theorem rep_80_6400 : Rep 80 6400 := by
  refine ⟨fun d => if d = 2 then 8 else if d = 4 then 2 else if d = 8 then 4
    else if d = 20 then 2 else if d = 40 then 2 else 1, ?_, ?_⟩
  · intro d _
    dsimp only
    split_ifs <;> norm_num
  · rw [properDivisors_80]
    decide

/-- No choice of positive exponents on 1, 2, 4, 5, 8, 10, 16, 20, 40 gives 160. -/
theorem not_rep_80_160 : ¬ Rep 80 160 := by
  rintro ⟨e, hpos, hsum⟩
  rw [properDivisors_80] at hpos hsum
  have h2 : 0 < e 2 := hpos 2 (by decide)
  have h4 : 0 < e 4 := hpos 4 (by decide)
  have h5 : 0 < e 5 := hpos 5 (by decide)
  have h8 : 0 < e 8 := hpos 8 (by decide)
  have h10 : 0 < e 10 := hpos 10 (by decide)
  have h16 : 0 < e 16 := hpos 16 (by decide)
  have h20 : 0 < e 20 := hpos 20 (by decide)
  have h40 : 0 < e 40 := hpos 40 (by decide)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, one_pow] at hsum
  -- every power is at least the divisor itself
  have l2 : 2 ^ 1 ≤ 2 ^ e 2 := Nat.pow_le_pow_right (by norm_num) h2
  have l4 : 4 ^ 1 ≤ 4 ^ e 4 := Nat.pow_le_pow_right (by norm_num) h4
  have l5 : 5 ^ 1 ≤ 5 ^ e 5 := Nat.pow_le_pow_right (by norm_num) h5
  have l8 : 8 ^ 1 ≤ 8 ^ e 8 := Nat.pow_le_pow_right (by norm_num) h8
  have l10 : 10 ^ 1 ≤ 10 ^ e 10 := Nat.pow_le_pow_right (by norm_num) h10
  have l16 : 16 ^ 1 ≤ 16 ^ e 16 := Nat.pow_le_pow_right (by norm_num) h16
  have l20 : 20 ^ 1 ≤ 20 ^ e 20 := Nat.pow_le_pow_right (by norm_num) h20
  have l40 : 40 ^ 1 ≤ 40 ^ e 40 := Nat.pow_le_pow_right (by norm_num) h40
  -- a divisor that is at least 8 cannot be squared or more
  have e8 : e 8 = 1 := by
    by_contra hcon
    have : 8 ^ 2 ≤ 8 ^ e 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have e10 : e 10 = 1 := by
    by_contra hcon
    have : 10 ^ 2 ≤ 10 ^ e 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have e16 : e 16 = 1 := by
    by_contra hcon
    have : 16 ^ 2 ≤ 16 ^ e 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have e20 : e 20 = 1 := by
    by_contra hcon
    have : 20 ^ 2 ≤ 20 ^ e 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have e40 : e 40 = 1 := by
    by_contra hcon
    have : 40 ^ 2 ≤ 40 ^ e 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  rw [e8, e10, e16, e20, e40] at hsum
  -- now 2 ^ e 2 + 4 ^ e 4 + 5 ^ e 5 = 65
  have b5 : e 5 < 3 := by
    by_contra hcon
    have : 5 ^ 3 ≤ 5 ^ e 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have b4 : e 4 < 4 := by
    by_contra hcon
    have : 4 ^ 4 ≤ 4 ^ e 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  have b2 : e 2 < 8 := by
    by_contra hcon
    have : 2 ^ 8 ≤ 2 ^ e 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith
  clear l2 l4 l5 l8 l10 l16 l20 l40
  generalize e 2 = a at *
  generalize e 4 = b at *
  generalize e 5 = c at *
  interval_cases c <;> interval_cases b <;> interval_cases a <;> omega

/-- 22 is a term of A394725 (target 2k) and not of the k^2 variant. -/
theorem twentyTwo : IsTerm 22 ∧ ¬ IsSquareTerm 22 :=
  ⟨rep_22_44, not_rep_22_484⟩

/-- 80 is a term of the k^2 variant and not of A394725 (target 2k). -/
theorem eighty : IsSquareTerm 80 ∧ ¬ IsTerm 80 :=
  ⟨rep_80_6400, not_rep_80_160⟩

/-- Main theorem: neither condition implies the other. -/
theorem incomparable :
    (∃ k, IsTerm k ∧ ¬ IsSquareTerm k) ∧ (∃ k, IsSquareTerm k ∧ ¬ IsTerm k) :=
  ⟨⟨22, twentyTwo⟩, ⟨80, eighty⟩⟩

end A394725

#print axioms A394725.twentyTwo
#print axioms A394725.eighty
#print axioms A394725.incomparable
