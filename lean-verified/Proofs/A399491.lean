/-
OEIS A399491: The smallest integer m > n such that (n^2+1)*(m^2+1) is a perfect square
(offset 1; data 7, 38, 117, 268, 515, 882, 41, ...).

Statement proved (formula): let n >= 1, write n^2 + 1 = d*f^2 with d squarefree, and let
eta = u + v*sqrt(d) be the least positive solution of u^2 - d*v^2 = -1.  Then
n + f*sqrt(d) = eta^j for an odd j >= 1, and a(n) is the rational part of eta^(j+2).
In particular a(n) = 4*n^3 + 3*n if j = 1 and a(n) < 4*n^3 + 3*n if j >= 3.
Also: (n^2+1)*(m^2+1) is a square iff m^2 - d*t^2 = -1 for some t, and the positive solutions
m + t*sqrt(d) of that equation are the odd powers of eta (see NegPell.exists_odd_pow).

a(n) is defined from the name of the entry, as the infimum of the set of natural numbers
m > n with (n^2+1)*(m^2+1) a perfect square; elements of Z[sqrt d] are elements of Mathlib's
`ℤ√d`, and "rational part" is the component `re`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.NegPell

namespace A399491

open NegPell

/-- a(n): the smallest integer m > n such that (n^2+1)*(m^2+1) is a perfect square. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}

/-- (n^2+1)*(m^2+1) is a square iff m^2 + 1 = d*t^2 for some t, where n^2 + 1 = d*f^2 with d
squarefree. -/
theorem isSquare_iff {n d f : ℕ} (hd : Squarefree d) (hf : 0 < f) (h : n ^ 2 + 1 = d * f ^ 2)
    (m : ℕ) : IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1)) ↔ ∃ t : ℕ, m ^ 2 + 1 = d * t ^ 2 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [h] at hs
    have h1 : f ^ 2 ∣ s ^ 2 := ⟨d * (m ^ 2 + 1), by rw [pow_two s, ← hs]; ring⟩
    obtain ⟨s1, rfl⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).mp h1
    have h3 : d * (m ^ 2 + 1) = s1 ^ 2 := by
      have : f ^ 2 * (d * (m ^ 2 + 1)) = f ^ 2 * s1 ^ 2 := by linear_combination hs
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have h4 : d ∣ s1 ^ 2 := ⟨m ^ 2 + 1, h3.symm⟩
    obtain ⟨t, rfl⟩ := (hd.dvd_pow_iff_dvd (by norm_num)).mp h4
    refine ⟨t, ?_⟩
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have : d * (m ^ 2 + 1) = d * (d * t ^ 2) := by rw [h3]; ring
    exact Nat.eq_of_mul_eq_mul_left hdpos this
  · rintro ⟨t, ht⟩
    exact ⟨d * f * t, by rw [h, ht]; ring⟩

theorem posSol_mk {d m t : ℕ} (hm : 0 < m) (h : m ^ 2 + 1 = d * t ^ 2) :
    PosSol (d : ℤ) (⟨m, t⟩ : ℤ√(d : ℤ)) := by
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  refine ⟨by show (0 : ℤ) < (m : ℤ); exact_mod_cast hm, by show (0 : ℤ) < (t : ℤ); exact_mod_cast ht, ?_⟩
  rw [Zsqrtd.norm_def]
  show (m : ℤ) * m - d * t * t = -1
  have : ((m : ℤ)) ^ 2 + 1 = d * (t : ℤ) ^ 2 := by exact_mod_cast h
  linear_combination this

/-- a(n) is the rational part of eta^(2i+3) when n + f sqrt d = eta^(2i+1). -/
theorem a_eq {n d f : ℕ} (hn : 0 < n) (hd : Squarefree d) (h : n ^ 2 + 1 = d * f ^ 2)
    {η : ℤ√(d : ℤ)} (hη : IsLeast (d : ℤ) η) (i : ℕ)
    (hi : (⟨n, f⟩ : ℤ√(d : ℤ)) = η ^ (2 * i + 1)) :
    (a n : ℤ) = (η ^ (2 * (i + 1) + 1)).re := by
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hP := hη.1.odd_pow (i + 1)
  have hmono := hη.1.re_strictMono
  have hni : (n : ℤ) = (η ^ (2 * i + 1)).re := by rw [← hi]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = (η ^ (2 * (i + 1) + 1)).re :=
    ⟨_, Int.toNat_of_nonneg hP.1.le⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = (η ^ (2 * (i + 1) + 1)).im :=
    ⟨_, Int.toNat_of_nonneg hP.2.1.le⟩
  have hmem : M ∈ {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))} := by
    refine ⟨?_, (isSquare_iff hd hf h M).mpr ⟨T, ?_⟩⟩
    · have : (n : ℤ) < M := by rw [hM, hni]; exact hmono (Nat.lt_succ_self i)
      exact_mod_cast this
    · have e := hP.eq
      rw [← hM, ← hT] at e
      have : (M : ℤ) ^ 2 + 1 = d * (T : ℤ) ^ 2 := by linarith
      exact_mod_cast this
  have hlow : ∀ m ∈ {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}, M ≤ m := by
    rintro m ⟨hnm, hsq⟩
    obtain ⟨t, ht⟩ := (isSquare_iff hd hf h m).mp hsq
    obtain ⟨k, hk⟩ := exists_odd_pow hη (posSol_mk (by omega) ht)
    have hmk : (m : ℤ) = (η ^ (2 * k + 1)).re := by rw [← hk]
    have hlt : (η ^ (2 * i + 1)).re < (η ^ (2 * k + 1)).re := by
      rw [← hni, ← hmk]; exact_mod_cast hnm
    have hik : i < k := hmono.lt_iff_lt.mp hlt
    have hle : (η ^ (2 * (i + 1) + 1)).re ≤ (η ^ (2 * k + 1)).re :=
      hmono.monotone (Nat.succ_le_of_lt hik)
    rw [← hM, ← hmk] at hle
    exact_mod_cast hle
  have : a n = M := le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨M, hmem⟩ hlow)
  rw [this, hM]

/-- Existence of the exponent: n + f*sqrt(d) = eta^j for an odd j, and a(n) is the rational part
of eta^(j+2). -/
theorem exists_exponent {n d f : ℕ} (hn : 0 < n) (hd : Squarefree d) (h : n ^ 2 + 1 = d * f ^ 2)
    {η : ℤ√(d : ℤ)} (hη : IsLeast (d : ℤ) η) :
    ∃ j : ℕ, Odd j ∧ (⟨n, f⟩ : ℤ√(d : ℤ)) = η ^ j ∧ (a n : ℤ) = (η ^ (j + 2)).re := by
  obtain ⟨i, hi⟩ := exists_odd_pow hη (posSol_mk hn h)
  exact ⟨2 * i + 1, ⟨i, rfl⟩, hi, a_eq hn hd h hη i hi⟩

/-- The formula: for every j with n + f*sqrt(d) = eta^j, j is odd, a(n) is the rational part of
eta^(j+2), a(n) = 4n^3 + 3n if j = 1, and a(n) < 4n^3 + 3n if j >= 3. -/
theorem formula {n d f : ℕ} (hn : 0 < n) (hd : Squarefree d) (h : n ^ 2 + 1 = d * f ^ 2)
    {η : ℤ√(d : ℤ)} (hη : IsLeast (d : ℤ) η) (j : ℕ) (hj : (⟨n, f⟩ : ℤ√(d : ℤ)) = η ^ j) :
    Odd j ∧ (a n : ℤ) = (η ^ (j + 2)).re ∧ (j = 1 → a n = 4 * n ^ 3 + 3 * n)
      ∧ (3 ≤ j → a n < 4 * n ^ 3 + 3 * n) := by
  have hnf := posSol_mk hn h
  have hodd : Odd j := odd_of_norm_pow hη.1.2.2 (by rw [← hj]; exact hnf.2.2)
  obtain ⟨i, rfl⟩ := hodd
  have ha := a_eq hn hd h hη i hj
  refine ⟨⟨i, rfl⟩, ha, ?_, ?_⟩
  · intro h1
    have hi0 : i = 0 := by omega
    subst hi0
    have hηn : η = ⟨n, f⟩ := by simpa using hj.symm
    have h3 := re_cube hη.1.2.2
    rw [show 2 * (0 + 1) + 1 = 3 by norm_num, h3, hηn] at ha
    have ha' : (a n : ℤ) = 4 * (n : ℤ) ^ 3 + 3 * n := ha
    exact_mod_cast ha'
  · intro h3
    have hi1 : 0 < i := by omega
    have hu : η.re < n := by
      have := hη.1.re_strictMono hi1
      simpa [← hj] using this
    have hv : η.im < f := by
      have := hη.1.im_strictMono hi1
      simpa [← hj] using this
    have e1 := hη.1.eq
    have e2 := hnf.eq
    simp only at e2
    have hmul : η ^ (2 * (i + 1) + 1) = (⟨n, f⟩ : ℤ√(d : ℤ)) * η ^ 2 := by rw [hj]; ring
    rw [hmul, re_mul_sq] at ha
    simp only at ha
    obtain ⟨hup, hvp, -⟩ := hη.1
    have hnp : (0 : ℤ) < n := by exact_mod_cast hn
    have hfp : (0 : ℤ) < f := lt_trans hvp hv
    have hdp : (0 : ℤ) < d := hnf.d_pos
    have k1 : η.re * η.re < (n : ℤ) * n := mul_self_lt_mul_self hup.le hu
    have k2 : η.re * η.im < (n : ℤ) * f := mul_lt_mul hu hv.le hvp hnp.le
    have k3 : (n : ℤ) * (η.re ^ 2 + d * η.im ^ 2) < n * (2 * (n : ℤ) ^ 2 + 1) := by
      apply mul_lt_mul_of_pos_left _ hnp
      nlinarith
    have k4 : 2 * (d : ℤ) * f * (η.re * η.im) < 2 * d * f * (n * f) :=
      mul_lt_mul_of_pos_left k2 (mul_pos (mul_pos two_pos hdp) hfp)
    have : (a n : ℤ) < 4 * (n : ℤ) ^ 3 + 3 * n := by
      rw [ha]
      nlinarith
    exact_mod_cast this

/-- For every n >= 1, a(n) <= 4n^3 + 3n (first comment of the entry). -/
theorem a_le {n : ℕ} (hn : 0 < n) : a n ≤ 4 * n ^ 3 + 3 * n := by
  refine Nat.sInf_le ⟨?_, (4 * n ^ 2 + 1) * (n ^ 2 + 1), by ring⟩
  nlinarith [pow_pos hn 3]

end A399491

#print axioms A399491.formula
#print axioms A399491.exists_exponent
#print axioms A399491.isSquare_iff
#print axioms NegPell.exists_odd_pow
#print axioms NegPell.exists_isLeast
#print axioms A399491.a_le
