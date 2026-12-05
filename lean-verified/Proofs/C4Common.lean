/-
Shared lemmas for the files of this directory.
Lean 4.35.0, Mathlib 56a005855ea1

1. `pow_add_exponent_modEq`: for k >= 1, L the exponent of the unit group of Z/kZ
   (the Carmichael function A002322(k)) and n at least every exponent in the prime
   factorization of k (i.e. n >= A051903(k)):  j^(n+L) == j^n (mod k) for every integer j.
2. `coeff_exp_sub_one_pow`: n! [x^n] (exp(x)-1)^i = Sum_{j=0..i} (-1)^(i+j) binomial(i,j) j^n.
3. `egf_coeff`: if G has integer coefficients g(i), then
   n! [x^n] G(exp(x)-1) = Sum_{i=0..N} g(i) * Sum_{j=0..i} (-1)^(i+j) binomial(i,j) j^n  for N >= n.
-/
import Mathlib

open PowerSeries

namespace OEISCommon

/-- `lam k` is the exponent of the group of units of `ZMod k`, i.e. the Carmichael
function A002322(k). -/
noncomputable def lam (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

theorem lam_dvd_totient (k : ℕ) [NeZero k] : lam k ∣ Nat.totient k := by
  unfold lam
  rw [← ZMod.card_units_eq_totient k]
  exact Group.exponent_dvd_card

theorem lam_pos (k : ℕ) [NeZero k] : 0 < lam k :=
  Nat.pos_of_dvd_of_pos (lam_dvd_totient k) (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k)))

/-- Prime power case. -/
theorem pow_add_lam_zmod_prime_pow (k : ℕ) [NeZero k] (p v : ℕ) (hp : p.Prime)
    (hpv : p ^ v ∣ k) (n : ℕ) (hn : v ≤ n) (j : ℤ) :
    ((j : ZMod (p ^ v)) ^ (n + lam k) = (j : ZMod (p ^ v)) ^ n) := by
  have : NeZero (p ^ v) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hj : (p : ℤ) ∣ j
  · have h0 : ∀ m, v ≤ m → (j : ZMod (p ^ v)) ^ m = 0 := by
      intro m hm
      have : ((p ^ v : ℕ) : ℤ) ∣ j ^ m := by
        obtain ⟨c, rfl⟩ := hj
        rw [mul_pow]
        push_cast
        exact Dvd.dvd.mul_right (pow_dvd_pow _ hm) _
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (j ^ m) (p ^ v)).mpr this
      simpa using h
    rw [h0 n hn, h0 (n + lam k) (by omega)]
  · have hcop : IsCoprime j ((p ^ v : ℕ) : ℤ) := by
      push_cast
      apply IsCoprime.pow_right
      rw [isCoprime_comm]
      exact (Prime.coprime_iff_not_dvd (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))).mpr hj
    have hunit : IsUnit (j : ZMod (p ^ v)) := by
      obtain ⟨a, b, hab⟩ := hcop
      have h := congrArg (Int.cast : ℤ → ZMod (p ^ v)) hab
      push_cast at h
      have hz : ((p : ZMod (p ^ v)) ^ v) = 0 := by
        have := ZMod.natCast_self (p ^ v)
        push_cast at this
        exact this
      rw [hz, mul_zero, add_zero] at h
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
    obtain ⟨u', hu'⟩ := hunit
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpv u'
    have h1 : u ^ lam k = 1 := Monoid.pow_exponent_eq_one u
    have h2 : u' ^ lam k = 1 := by
      rw [← hu, ← map_pow, h1, map_one]
    have h3 : (j : ZMod (p ^ v)) ^ lam k = 1 := by
      rw [← hu', ← Units.val_pow_eq_pow_val, h2, Units.val_one]
    rw [pow_add, h3, mul_one]

/-- For every integer `j`: `j^(n + lam k) ≡ j^n (mod k)` as soon as `n` is at least every
exponent in the prime factorization of `k`. -/
theorem pow_add_lam_modEq (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) (j : ℤ) :
    j ^ (n + lam k) ≡ j ^ n [ZMOD k] := by
  rw [Int.modEq_iff_dvd]
  have key : k ∣ (j ^ n - j ^ (n + lam k)).natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hpv
    have hv : v ≤ n := le_trans ((hp.pow_dvd_iff_le_factorization (NeZero.ne k)).mp hpv) (hn p)
    have h := pow_add_lam_zmod_prime_pow k p v hp hpv n hv j
    rw [← Int.natCast_dvd]
    have h' : ((j ^ n - j ^ (n + lam k) : ℤ) : ZMod (p ^ v)) = 0 := by
      push_cast
      rw [h, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  exact Int.natCast_dvd.mpr key

/-- `D i n = Sum_{j=0..i} (-1)^(i+j) binomial(i,j) j^n`  (this is `i! * Stirling2(n,i)`). -/
def D (i n : ℕ) : ℤ := ∑ j ∈ Finset.range (i + 1), (-1) ^ (i + j) * (i.choose j : ℤ) * (j : ℤ) ^ n

theorem D_modEq (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) (i : ℕ) :
    D i (n + lam k) ≡ D i n [ZMOD k] := by
  unfold D
  apply Int.ModEq.sum
  intro j _
  exact Int.ModEq.mul_left _ (by simpa using pow_add_lam_modEq k n hn (j : ℤ))

/-- `n! [x^n] (exp(x)-1)^i = D i n`. -/
theorem coeff_exp_sub_one_pow (i n : ℕ) :
    (n.factorial : ℚ) * coeff n ((exp ℚ - 1) ^ i) = (D i n : ℚ) := by
  have h : (exp ℚ - 1) ^ i =
      ∑ j ∈ Finset.range (i + 1), rescale (j : ℚ) (exp ℚ) * (-1) ^ (i - j) * (i.choose j : ℚ⟦X⟧) := by
    rw [sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [exp_pow_eq_rescale_exp]
  rw [h, map_sum, Finset.mul_sum, D]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign : ((-1 : ℚ⟦X⟧) ^ (i - j)) = C ((-1 : ℚ) ^ (i + j)) := by
    have : (-1 : ℚ) ^ (i + j) = (-1) ^ (i - j) := by
      have : i + j = (i - j) + 2 * j := by omega
      rw [this, pow_add, pow_mul]; simp
    rw [this]; simp
  have hch : ((i.choose j : ℕ) : ℚ⟦X⟧) = C ((i.choose j : ℕ) : ℚ) := by simp
  rw [hsign, hch, mul_assoc, ← map_mul, mul_comm (rescale (j : ℚ) (exp ℚ)), coeff_C_mul,
    coeff_rescale, coeff_exp]
  have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hal : algebraMap ℚ ℚ (1 / (n.factorial : ℚ)) = 1 / (n.factorial : ℚ) := rfl
  rw [hal]
  field_simp

theorem constantCoeff_exp_sub_one : constantCoeff (exp ℚ - 1) = 0 := by
  simp

theorem hasSubst_exp_sub_one : HasSubst (exp ℚ - 1) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_exp_sub_one

/-- `D i n = 0` for `i > n`. -/
theorem D_eq_zero_of_lt (i n : ℕ) (h : n < i) : D i n = 0 := by
  have h1 := coeff_exp_sub_one_pow i n
  have h2 : coeff n ((exp ℚ - 1) ^ i) = 0 := by
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero i constantCoeff_exp_sub_one)
    exact_mod_cast h
  rw [h2, mul_zero] at h1
  exact_mod_cast h1.symm

/-- The image in `ℚ⟦X⟧` of an integer power series. -/
noncomputable abbrev toQ (G : ℤ⟦X⟧) : ℚ⟦X⟧ := G.map (Int.castRingHom ℚ)

/-- If `G` has integer coefficients, then for `N ≥ n`:
`n! [x^n] G(exp(x)-1) = Sum_{i=0..N} g(i) * D i n`. -/
theorem egf_coeff (G : ℤ⟦X⟧) (n N : ℕ) (hN : n ≤ N) :
    (n.factorial : ℚ) * coeff n ((toQ G).subst (exp ℚ - 1)) =
      ((∑ i ∈ Finset.range (N + 1), coeff i G * D i n : ℤ) : ℚ) := by
  rw [coeff_subst' hasSubst_exp_sub_one]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [← coeff_exp_sub_one_pow i n]
    simp [toQ]
    ring
  · intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    apply hi
    have hlt : n < i := by omega
    have h1 := coeff_exp_sub_one_pow i n
    rw [D_eq_zero_of_lt i n hlt] at h1
    have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have : coeff n ((exp ℚ - 1) ^ i) = 0 := by
      have h1' : (n.factorial : ℚ) * coeff n ((exp ℚ - 1) ^ i) = 0 := by rw [h1]; simp
      rcases mul_eq_zero.mp h1' with h | h
      · exact absurd h hn0
      · exact h
    rw [this, smul_zero]

/-- Main theorem (Bala's general conjecture, with the Carmichael function):
if `G` is a power series with integer coefficients and `a(n) = n! [x^n] G(exp(x)-1)`, then
`a(n + lam k) ≡ a(n) (mod k)` for all `n` at least the largest exponent in the prime
factorization of `k`. -/
theorem egf_periodic (G : ℤ⟦X⟧) (a : ℕ → ℤ)
    (ha : ∀ n, (a n : ℚ) = (n.factorial : ℚ) * coeff n ((toQ G).subst (exp ℚ - 1)))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) :
    a (n + lam k) ≡ a n [ZMOD k] := by
  have h1 : a (n + lam k) = ∑ i ∈ Finset.range (n + lam k + 1), coeff i G * D i (n + lam k) := by
    have := (ha (n + lam k)).trans (egf_coeff G (n + lam k) (n + lam k) le_rfl)
    exact_mod_cast this
  have h2 : a n = ∑ i ∈ Finset.range (n + lam k + 1), coeff i G * D i n := by
    have := (ha n).trans (egf_coeff G n (n + lam k) (by omega))
    exact_mod_cast this
  rw [h1, h2]
  apply Int.ModEq.sum
  intro i _
  exact Int.ModEq.mul_left _ (D_modEq k n hn i)

/-- The same with any multiple of `lam k` as period, in particular `phi(k)`. -/
theorem egf_periodic_mul (G : ℤ⟦X⟧) (a : ℕ → ℤ)
    (ha : ∀ n, (a n : ℚ) = (n.factorial : ℚ) * coeff n ((toQ G).subst (exp ℚ - 1)))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) (m : ℕ) :
    a (n + m * lam k) ≡ a n [ZMOD k] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := egf_periodic G a ha k (n + m * lam k) (fun p => le_trans (hn p) (by omega))
    have e : n + (m + 1) * lam k = n + m * lam k + lam k := by ring
    rw [e]
    exact h.trans ih

theorem egf_periodic_totient (G : ℤ⟦X⟧) (a : ℕ → ℤ)
    (ha : ∀ n, (a n : ℚ) = (n.factorial : ℚ) * coeff n ((toQ G).subst (exp ℚ - 1)))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) :
    a (n + Nat.totient k) ≡ a n [ZMOD k] := by
  obtain ⟨m, hm⟩ := lam_dvd_totient k
  rw [hm, mul_comm]
  exact egf_periodic_mul G a ha k n hn m

end OEISCommon

#print axioms OEISCommon.egf_periodic
#print axioms OEISCommon.egf_periodic_totient
