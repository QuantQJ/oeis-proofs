/-
Størmer's theorem for the Pell equation, and two consequences used to make the Pell
enumeration finite for a given prime set without a height bound.

Let `b` be a solution of `x ^ 2 - d * y ^ 2 = 1` with `b.x > 1`, `b.y > 0`, `d > 0`.

Main results:

* `pow_x_y`: `(b ^ n).x = X_n` and `(b ^ n).y = b.y * R_n`, for the integer sequences
  `powSeq b.x n = (X_n, R_n)`.
* `stormer`: for `n ≥ 2`, the ordinate of `b ^ n` has a prime factor not dividing `d`.
* `index_le`: if `t₀ ∣ (b ^ M).y` and every prime factor of `(b ^ n).y` divides `d` or `t₀`, then
  `n ≤ M`.
* `isFundamental_of_no_small`: a criterion for a solution to be fundamental, by excluding
  solutions with small ordinate.
-/
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic
import Smooth139.PellReduction

namespace Smooth139

open Pell

/-! ### Powers of a solution -/

/-- The sequences `X_n`, `R_n` with `(u + v √d) ^ n = X_n + v R_n √d` when `u ^ 2 - d v ^ 2 = 1`:
`X_0 = 1`, `R_0 = 0`, `X_{n+1} = u X_n + (u ^ 2 - 1) R_n`, `R_{n+1} = u R_n + X_n`. -/
def powSeq (u : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (u * (powSeq u n).1 + (u ^ 2 - 1) * (powSeq u n).2, u * (powSeq u n).2 + (powSeq u n).1)

lemma pow_x_y {d : ℤ} (b : Solution₁ d) (n : ℕ) :
    (b ^ n).x = (powSeq b.x n).1 ∧ (b ^ n).y = b.y * (powSeq b.x n).2 := by
  induction n with
  | zero => simp [powSeq]
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    constructor
    · rw [pow_succ_x, hx, hy]
      have := b.prop_y
      simp only [powSeq]
      linear_combination ((powSeq b.x n).2) * this
    · rw [pow_succ_y, hx, hy]
      simp only [powSeq]
      ring

/-- Expansion of `X_n` and `R_n` modulo `(u ^ 2 - 1) ^ 2`, multiplied by `u ^ 3`. -/
lemma powSeq_mod_sq (u : ℤ) (n : ℕ) :
    ∃ A B : ℤ,
      (powSeq u n).1 * u ^ 3 =
        u ^ (n + 3) + (n.choose 2 : ℤ) * u ^ (n + 1) * (u ^ 2 - 1) + (u ^ 2 - 1) ^ 2 * A ∧
      (powSeq u n).2 * u ^ 3 =
        (n : ℤ) * u ^ (n + 2) + (n.choose 3 : ℤ) * u ^ n * (u ^ 2 - 1) + (u ^ 2 - 1) ^ 2 * B := by
  induction n with
  | zero => exact ⟨0, 0, by simp [powSeq], by simp [powSeq]⟩
  | succ n ih =>
    obtain ⟨A, B, hA, hB⟩ := ih
    refine ⟨u * A + (n.choose 3 : ℤ) * u ^ n + (u ^ 2 - 1) * B, u * B + A, ?_, ?_⟩
    · have hc : (((n + 1).choose 2 : ℕ) : ℤ) = (n.choose 2 : ℤ) + n := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
        push_cast
        ring
      simp only [powSeq]
      rw [hc]
      linear_combination u * hA + (u ^ 2 - 1) * hB
    · have hc : (((n + 1).choose 3 : ℕ) : ℤ) = (n.choose 3 : ℤ) + n.choose 2 := by
        rw [Nat.choose_succ_succ' n 2]
        push_cast
        ring
      simp only [powSeq]
      rw [hc]
      push_cast
      linear_combination u * hB + hA

/-- Elementary inequalities for one step of `powSeq`, for `u ≥ 2`, `X ≥ 1`, `R ≥ 0`. -/
lemma powSeq_step {u X R : ℤ} (hu : 2 ≤ u) (hX : 1 ≤ X) (hR : 0 ≤ R) :
    2 * X ≤ u * X + (u ^ 2 - 1) * R ∧ 2 * R + X ≤ u * R + X := by
  have hE : 0 ≤ u ^ 2 - 1 := by nlinarith
  have h3 : 0 ≤ (u ^ 2 - 1) * R := mul_nonneg hE hR
  have h4 : 2 * X ≤ u * X := mul_le_mul_of_nonneg_right hu (by omega)
  have h5 : 2 * R ≤ u * R := mul_le_mul_of_nonneg_right hu hR
  constructor <;> linarith

lemma powSeq_bounds {u : ℤ} (hu : 2 ≤ u) (n : ℕ) :
    1 ≤ (powSeq u n).1 ∧ (n : ℤ) ≤ (powSeq u n).2 := by
  induction n with
  | zero => simp [powSeq]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    obtain ⟨s1, s2⟩ := powSeq_step hu h1 (le_trans hn h2)
    simp only [powSeq]
    push_cast
    constructor <;> linarith

lemma lt_powSeq {u : ℤ} (hu : 2 ≤ u) {n : ℕ} (hn : 2 ≤ n) : (n : ℤ) < (powSeq u n).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2⟩ := powSeq_bounds hu m
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨s1, s2⟩ := powSeq_step hu h1 (by linarith)
  simp only [powSeq]
  push_cast
  linarith

lemma powSeq_fst_lt {u : ℤ} (hu : 2 ≤ u) (n : ℕ) : (powSeq u n).1 < (powSeq u (n + 1)).1 := by
  obtain ⟨h1, h2⟩ := powSeq_bounds hu n
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  obtain ⟨s1, s2⟩ := powSeq_step hu h1 (le_trans hn h2)
  simp only [powSeq]
  linarith

/-- The abscissae of the powers of a solution with `x > 1` increase strictly. -/
lemma x_pow_strictMono {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) :
    StrictMono fun n : ℕ => (b ^ n).x := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [(pow_x_y b n).1, (pow_x_y b (n + 1)).1]
  exact powSeq_fst_lt (by omega) n

lemma one_lt_x_pow {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) {m : ℕ} (hm : 0 < m) :
    1 < (b ^ m).x := by
  have := x_pow_strictMono b hx hm
  simpa using this

lemma y_pow_pos' {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) (hy : 0 < b.y) {m : ℕ} (hm : 0 < m) :
    0 < (b ^ m).y := by
  rw [(pow_x_y b m).2]
  have h := (powSeq_bounds (by omega : 2 ≤ b.x) m).2
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact mul_pos hy (by omega)

/-! ### Størmer's theorem -/

/-- A prime dividing `d` does not divide the abscissa of a solution. -/
lemma not_dvd_x_of_dvd_d {d : ℤ} (b : Solution₁ d) {r : ℕ} (hr : r.Prime) (hrd : (r : ℤ) ∣ d) :
    ¬ (r : ℤ) ∣ b.x := by
  intro hrx
  have h1 : (r : ℤ) ∣ 1 := by
    rw [← b.prop]
    exact dvd_sub (Dvd.dvd.pow hrx two_ne_zero) (Dvd.dvd.mul_right hrd _)
  have h2 : r ∣ 1 := by exact_mod_cast h1
  exact hr.one_lt.ne' (Nat.dvd_one.mp h2)

/-- Størmer's theorem for a prime exponent. -/
lemma exists_prime_dvd_y_pow_prime {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) {q : ℕ}
    (hq : q.Prime) : ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ (b ^ q).y ∧ ¬ (r : ℤ) ∣ d := by
  set u := b.x with hu
  have hu2 : 2 ≤ u := by omega
  have hE : u ^ 2 - 1 = d * b.y ^ 2 := b.prop_y.symm
  have hdE : d ∣ u ^ 2 - 1 := ⟨b.y ^ 2, hE⟩
  -- it suffices to find a prime factor of `R_q` not dividing `d`
  suffices h : ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ (powSeq u q).2 ∧ ¬ (r : ℤ) ∣ d by
    obtain ⟨r, hr, hrR, hrd⟩ := h
    exact ⟨r, hr, by rw [(pow_x_y b q).2]; exact Dvd.dvd.mul_left hrR _, hrd⟩
  by_cases hq2 : q = 2
  · -- `R_2 = 2 u`
    subst hq2
    obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd (by omega : u.natAbs ≠ 1)
    have hru' : (r : ℤ) ∣ u := Int.natCast_dvd.mpr hru
    refine ⟨r, hr, ?_, fun hrd => not_dvd_x_of_dvd_d b hr hrd hru'⟩
    have : (powSeq u 2).2 = 2 * u := by simp [powSeq]; ring
    rw [this]
    exact Dvd.dvd.mul_left hru' _
  by_cases hq3 : q = 3
  · -- `R_3 = (2 u - 1) (2 u + 1)`
    subst hq3
    have hR : (powSeq u 3).2 = (2 * u - 1) * (2 * u + 1) := by simp [powSeq]; ring
    obtain ⟨r₁, hr₁, h₁⟩ := Nat.exists_prime_and_dvd (by omega : (2 * u - 1).natAbs ≠ 1)
    obtain ⟨r₂, hr₂, h₂⟩ := Nat.exists_prime_and_dvd (by omega : (2 * u + 1).natAbs ≠ 1)
    have h₁' : (r₁ : ℤ) ∣ 2 * u - 1 := Int.natCast_dvd.mpr h₁
    have h₂' : (r₂ : ℤ) ∣ 2 * u + 1 := Int.natCast_dvd.mpr h₂
    by_cases hd₁ : (r₁ : ℤ) ∣ d
    · by_cases hd₂ : (r₂ : ℤ) ∣ d
      · exfalso
        -- both primes divide `3`
        have e₁ : (3 : ℤ) = (2 * u - 1) * (2 * u + 1) - 4 * (u ^ 2 - 1) := by ring
        have t₁ : (r₁ : ℤ) ∣ 3 := by
          rw [e₁]
          exact dvd_sub (Dvd.dvd.mul_right h₁' _) (Dvd.dvd.mul_left (hd₁.trans hdE) _)
        have t₂ : (r₂ : ℤ) ∣ 3 := by
          rw [e₁]
          exact dvd_sub (Dvd.dvd.mul_left h₂' _) (Dvd.dvd.mul_left (hd₂.trans hdE) _)
        have s₁ : r₁ = 3 := (Nat.prime_dvd_prime_iff_eq hr₁ Nat.prime_three).mp (by exact_mod_cast t₁)
        have s₂ : r₂ = 3 := (Nat.prime_dvd_prime_iff_eq hr₂ Nat.prime_three).mp (by exact_mod_cast t₂)
        subst s₁ s₂
        have : ((3 : ℕ) : ℤ) ∣ 2 := by
          have e : (2 : ℤ) = (2 * u + 1) - (2 * u - 1) := by ring
          rw [e]
          exact dvd_sub h₂' h₁'
        norm_num at this
      · exact ⟨r₂, hr₂, by rw [hR]; exact Dvd.dvd.mul_left h₂' _, hd₂⟩
    · exact ⟨r₁, hr₁, by rw [hR]; exact Dvd.dvd.mul_right h₁' _, hd₁⟩
  -- `q ≥ 5`
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    rcases Nat.lt_or_ge q 5 with h | h
    · interval_cases q
      · exact absurd rfl hq2
      · exact absurd rfl hq3
      · exact absurd hq (by decide)
    · exact h
  by_contra hcon
  have hall : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (powSeq u q).2 → (r : ℤ) ∣ d := by
    intro r hr hrR
    by_contra hrd
    exact hcon ⟨r, hr, hrR, hrd⟩
  set R := (powSeq u q).2 with hR
  obtain ⟨A, B, -, hB⟩ := powSeq_mod_sq u q
  rw [← hR] at hB
  have hRq : (q : ℤ) < R := lt_powSeq hu2 (by omega)
  have hRpos : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg q) hRq
  -- every prime factor of `R` is `q`
  have honly : ∀ {r : ℕ}, r.Prime → r ∣ R.natAbs → r = q := by
    intro r hr hrN
    have hrR : (r : ℤ) ∣ R := Int.natCast_dvd.mpr hrN
    have hrd := hall r hr hrR
    have hrE : (r : ℤ) ∣ u ^ 2 - 1 := hrd.trans hdE
    have e : (q : ℤ) * u ^ (q + 2) =
        R * u ^ 3 - (q.choose 3 : ℤ) * u ^ q * (u ^ 2 - 1) - (u ^ 2 - 1) ^ 2 * B := by
      rw [hB]; ring
    have h1 : (r : ℤ) ∣ (q : ℤ) * u ^ (q + 2) := by
      rw [e]
      exact dvd_sub (dvd_sub (Dvd.dvd.mul_right hrR _) (Dvd.dvd.mul_left hrE _))
        (Dvd.dvd.mul_right (Dvd.dvd.pow hrE two_ne_zero) _)
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_or_dvd h1 with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (by exact_mod_cast h)
    · exact absurd ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow h) (not_dvd_x_of_dvd_d b hr hrd)
  have hNpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : R.natAbs ≠ 0) honly
  set e := R.natAbs.primeFactorsList.length with he
  have hNR : (R.natAbs : ℤ) = R := Int.natAbs_of_nonneg hRpos.le
  have he2 : 2 ≤ e := by
    by_contra hlt
    have hle : e ≤ 1 := by omega
    have : R.natAbs ≤ q := by
      rw [hNpow]
      calc q ^ e ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hle
        _ = q := pow_one q
    have : (R.natAbs : ℤ) ≤ q := by exact_mod_cast this
    omega
  have hq2R : ((q : ℤ)) ^ 2 ∣ R := by
    rw [← hNR, hNpow]
    push_cast
    exact pow_dvd_pow _ he2
  have hqR : (q : ℤ) ∣ R := (dvd_pow_self _ two_ne_zero).trans hq2R
  have hqd := hall q hq hqR
  have hqE : (q : ℤ) ∣ u ^ 2 - 1 := hqd.trans hdE
  have hqC : (q : ℤ) ∣ (q.choose 3 : ℤ) := by
    exact_mod_cast Nat.Prime.dvd_choose_self hq (by norm_num : (3 : ℕ) ≠ 0) (by omega : 3 < q)
  have e2 : (q : ℤ) * u ^ (q + 2) =
      R * u ^ 3 - (q.choose 3 : ℤ) * u ^ q * (u ^ 2 - 1) - (u ^ 2 - 1) ^ 2 * B := by
    rw [hB]; ring
  have h2 : (q : ℤ) ^ 2 ∣ (q : ℤ) * u ^ (q + 2) := by
    rw [e2]
    refine dvd_sub (dvd_sub (Dvd.dvd.mul_right hq2R _) ?_)
      (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hqE 2) _)
    have : (q : ℤ) ^ 2 ∣ ((q.choose 3 : ℤ) * (u ^ 2 - 1)) * u ^ q := by
      rw [sq]
      exact Dvd.dvd.mul_right (mul_dvd_mul hqC hqE) _
    convert this using 1
    ring
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h3 : (q : ℤ) ∣ u ^ (q + 2) := by
    rw [sq] at h2
    exact (mul_dvd_mul_iff_left hq0).mp h2
  exact not_dvd_x_of_dvd_d b hq hqd ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h3)

/-- **Størmer's theorem.**  If `b` solves `x ^ 2 - d * y ^ 2 = 1` with `b.x > 1`, then for
`n ≥ 2` the ordinate of `b ^ n` has a prime factor that does not divide `d`. -/
theorem stormer {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ (b ^ n).y ∧ ¬ (r : ℤ) ∣ d := by
  have hq := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  have hpow : b ^ n = (b ^ m) ^ n.minFac := by
    rw [← pow_mul, mul_comm, ← hm]
  rw [hpow]
  exact exists_prime_dvd_y_pow_prime (b ^ m) (one_lt_x_pow b hx hm0) hq

/-! ### A bound for the index -/

/-- Let `b` solve `x ^ 2 - d * y ^ 2 = 1` with `b.x > 1`, `b.y > 0`, `d > 0`.  If `t₀` divides the
ordinate of `b ^ M` and every prime factor of the ordinate of `b ^ n` divides `d` or `t₀`, then
`n ≤ M`. -/
theorem index_le {d : ℤ} (hd : 0 < d) (b : Solution₁ d) (hx : 1 < b.x) (hy : 0 < b.y)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {t₀ : ℕ} (ht₀ : (t₀ : ℤ) ∣ (b ^ M).y)
    (hsm : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (b ^ n).y → (r : ℤ) ∣ d ∨ r ∣ t₀) : n ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  have hyn := y_pow_pos' b hx hy hn
  have hyM := y_pow_pos' b hx hy hM
  set t := Nat.gcd t₀ (b ^ n).y.natAbs with ht
  have htpos : 0 < t := Nat.gcd_pos_of_pos_right _ (by omega)
  have htZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast htpos
  obtain ⟨en, hen⟩ : (t : ℤ) ∣ (b ^ n).y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨eM, heM⟩ : (t : ℤ) ∣ (b ^ M).y :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans ht₀
  have henpos : 0 < en := by
    by_contra h
    rw [not_lt] at h
    have : (t : ℤ) * en ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htZ.le h
    omega
  have heMpos : 0 < eM := by
    by_contra h
    rw [not_lt] at h
    have : (t : ℤ) * eM ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htZ.le h
    omega
  -- solutions for `d * t ^ 2`
  have pn : (b ^ n).x ^ 2 - (d * (t : ℤ) ^ 2) * en ^ 2 = 1 := by
    have := (b ^ n).prop
    rw [hen] at this
    linear_combination this
  have pM : (b ^ M).x ^ 2 - (d * (t : ℤ) ^ 2) * eM ^ 2 = 1 := by
    have := (b ^ M).prop
    rw [heM] at this
    linear_combination this
  set cn : Solution₁ (d * (t : ℤ) ^ 2) := Solution₁.mk _ _ pn with hcn
  set cM : Solution₁ (d * (t : ℤ) ^ 2) := Solution₁.mk _ _ pM with hcM
  have hcnx : cn.x = (b ^ n).x := Solution₁.x_mk _ _ _
  have hcny : cn.y = en := Solution₁.y_mk _ _ _
  have hcMx : cM.x = (b ^ M).x := Solution₁.x_mk _ _ _
  have hxn : 1 < cn.x := by rw [hcnx]; exact one_lt_x_pow b hx hn
  have hxM : 1 < cM.x := by rw [hcMx]; exact one_lt_x_pow b hx hM
  have hd' : 0 < d * (t : ℤ) ^ 2 := by positivity
  obtain ⟨c₁, hc₁⟩ := IsFundamental.exists_of_not_isSquare hd'
    (Solution₁.d_nonsquare_of_one_lt_x hxn)
  obtain ⟨j, hj⟩ := hc₁.eq_pow_of_nonneg (by omega : 0 < cn.x) (by rw [hcny]; omega)
  have hj1 : j = 1 := by
    by_contra hj1
    rcases Nat.lt_or_ge j 2 with h | h
    · have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hj
      rw [hj, Solution₁.x_one] at hxn
      exact lt_irrefl _ hxn
    · obtain ⟨r, hr, hry, hrd⟩ := stormer c₁ hc₁.1 h
      rw [← hj, hcny] at hry
      have hryn : (r : ℤ) ∣ (b ^ n).y := by rw [hen]; exact Dvd.dvd.mul_left hry _
      rcases hsm r hr hryn with h1 | h1
      · exact hrd (Dvd.dvd.mul_right h1 _)
      · have hrt : r ∣ t := Nat.dvd_gcd h1 (Int.natCast_dvd.mp hryn)
        have hrt' : (r : ℤ) ∣ (t : ℤ) := by exact_mod_cast hrt
        exact hrd (Dvd.dvd.mul_left (Dvd.dvd.pow hrt' two_ne_zero) _)
  rw [hj1, pow_one] at hj
  have hle := hc₁.2.2 hxM
  rw [← hj, hcnx, hcMx] at hle
  have hstrict : (b ^ M).x < (b ^ n).x := x_pow_strictMono b hx hlt
  omega

/-! ### A criterion for fundamental solutions -/

lemma not_isSquare_of_between {m s : ℕ} (h1 : s * s < m) (h2 : m < (s + 1) * (s + 1)) :
    ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  have h3 : s < r := Nat.mul_self_lt_mul_self_iff.mp h1
  have h4 : r < s + 1 := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

/-- If `a` solves `x ^ 2 - D * y ^ 2 = 1` with `a.x > 1`, `a.y > 0`, and `1 + D * w ^ 2` is not
a square for `1 ≤ w ≤ V`, where `a.x < 2 D (V + 1) ^ 2 + 1`, then `a` is the fundamental
solution. -/
theorem isFundamental_of_no_small {D : ℕ} (hD : 0 < D) (a : Solution₁ (D : ℤ)) (hx : 1 < a.x)
    (hy : 0 < a.y) (V : ℕ) (hV : a.x < 2 * (D : ℤ) * ((V : ℤ) + 1) ^ 2 + 1)
    (hns : ∀ w : ℕ, 1 ≤ w → w ≤ V → ¬ IsSquare (1 + D * w ^ 2)) : IsFundamental a := by
  have hd : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  obtain ⟨a₁, h₁⟩ := IsFundamental.exists_of_not_isSquare hd
    (Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, hn⟩ := h₁.eq_pow_of_nonneg (by omega : 0 < a.x) hy.le
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [pow_zero] at hn
      rw [hn, Solution₁.x_one] at hx
      exact absurd hx (lt_irrefl _)
    · rw [pow_one] at hn
      rw [hn]
      exact h₁
  · exfalso
    have hmono : (a₁ ^ 2).x ≤ (a₁ ^ n).x := (x_pow_strictMono a₁ h₁.1).monotone h
    rw [← hn] at hmono
    have hx2 : (a₁ ^ 2).x = 2 * a₁.x ^ 2 - 1 := by
      rw [pow_two, Solution₁.x_mul]
      have := a₁.prop_y
      linear_combination this
    have hy1 := h₁.2.1
    set w := a₁.y.natAbs with hw
    have hwy : (w : ℤ) = a₁.y := Int.natAbs_of_nonneg hy1.le
    have hpx := a₁.prop_x
    rw [← hwy] at hpx
    have hwV : w ≤ V := by
      by_contra hcon
      rw [not_le] at hcon
      have h5 : ((V : ℤ) + 1) ≤ (w : ℤ) := by exact_mod_cast hcon
      have h6 : ((V : ℤ) + 1) ^ 2 ≤ (w : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      nlinarith
    have hw1 : 1 ≤ w := by
      have : (0 : ℤ) < (w : ℤ) := by rw [hwy]; exact hy1
      exact_mod_cast this
    apply hns w hw1 hwV
    refine ⟨a₁.x.natAbs, ?_⟩
    have h7 : ((1 + D * w ^ 2 : ℕ) : ℤ) = ((a₁.x.natAbs * a₁.x.natAbs : ℕ) : ℤ) := by
      push_cast
      rw [← hpx, abs_mul_abs_self]
      ring
    exact_mod_cast h7

end Smooth139

#print axioms Smooth139.stormer
#print axioms Smooth139.index_le
#print axioms Smooth139.isFundamental_of_no_small
