/-
The complete list of consecutive pairs built only from the primes 2 and 3.

Main result: if `n` and `n + 1` both have all prime factors in `{2, 3}`, then `n ∈ {1, 2, 3, 8}`,
and conversely.  In music-theory terms: the only superparticular ratios in the 3-limit are
2/1 (octave), 3/2 (fifth), 4/3 (fourth) and 9/8 (whole tone).
-/
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic

namespace ThreeLimit

/-- Powers of three modulo 80 cycle through `1, 3, 9, 27`. -/
lemma three_pow_mod (d : ℕ) :
    3 ^ d % 80 = 1 ∨ 3 ^ d % 80 = 3 ∨ 3 ^ d % 80 = 9 ∨ 3 ^ d % 80 = 27 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Powers of two from `2 ^ 4` on cycle through `16, 32, 64, 48` modulo 80. -/
lemma two_pow_mod (a : ℕ) :
    2 ^ (a + 4) % 80 = 16 ∨ 2 ^ (a + 4) % 80 = 32 ∨ 2 ^ (a + 4) % 80 = 64 ∨
      2 ^ (a + 4) % 80 = 48 := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 from by ring, pow_succ]
    omega

/-- A positive number whose prime factors are all `2` or `3` is `2 ^ a * 3 ^ b`. -/
lemma exists_rep (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p = 2 ∨ p = 3) : ∃ a b, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · have hp := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact hm hk
      have hlt : k < m := by
        have h2 := hp.two_le
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        calc k < m.minFac * k := by nlinarith
          _ = m := hk.symm
      obtain ⟨a, b, hab⟩ := ih k hlt hk0
        (fun p pp hpk => h p pp (hk ▸ Dvd.dvd.mul_left hpk _))
      rcases h _ hp (Nat.minFac_dvd m) with h2 | h3
      · refine ⟨a + 1, b, ?_⟩
        rw [hk, h2, hab]; ring
      · refine ⟨a, b + 1, ?_⟩
        rw [hk, h3, hab]; ring

/-- **The 3-limit table is complete.** -/
theorem consecutive_three_limit (n : ℕ)
    (h1 : n ∈ Nat.factoredNumbers {2, 3}) (h2 : n + 1 ∈ Nat.factoredNumbers {2, 3}) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 8 := by
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers h1
  rw [Nat.mem_factoredNumbers'] at h1 h2
  obtain ⟨a, b, hab⟩ := exists_rep n hn0 (fun p pp hd => by simpa using h1 p pp hd)
  obtain ⟨c, d, hcd⟩ := exists_rep (n + 1) (by omega) (fun p pp hd => by simpa using h2 p pp hd)
  -- `n` and `n + 1` cannot both be even, nor both divisible by three
  have h2' : a = 0 ∨ c = 0 := by
    by_contra hcon
    push Not at hcon
    have e1 : 2 ∣ n := hab ▸ Dvd.dvd.mul_right (dvd_pow_self 2 hcon.1) _
    have e2 : 2 ∣ n + 1 := hcd ▸ Dvd.dvd.mul_right (dvd_pow_self 2 hcon.2) _
    omega
  have h3' : b = 0 ∨ d = 0 := by
    by_contra hcon
    push Not at hcon
    have e1 : 3 ∣ n := hab ▸ Dvd.dvd.mul_left (dvd_pow_self 3 hcon.1) _
    have e2 : 3 ∣ n + 1 := hcd ▸ Dvd.dvd.mul_left (dvd_pow_self 3 hcon.2) _
    omega
  rcases h2' with rfl | rfl <;> rcases h3' with rfl | rfl
  · -- n = 1
    left; simpa using hab
  · -- n = 3 ^ b and n + 1 = 2 ^ c
    simp only [pow_zero, one_mul, mul_one] at hab hcd
    have hb := three_pow_mod b
    by_cases hc : c < 4
    · have h3pos : 0 < 3 ^ b := by positivity
      interval_cases c <;> simp at hcd <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, c = e + 4 := ⟨c - 4, by omega⟩
      have := two_pow_mod e
      omega
  · -- n = 2 ^ a and n + 1 = 3 ^ d
    simp only [pow_zero, one_mul, mul_one] at hab hcd
    have hd := three_pow_mod d
    by_cases ha : a < 4
    · interval_cases a <;> simp at hab <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, a = e + 4 := ⟨a - 4, by omega⟩
      have := two_pow_mod e
      omega
  · -- n + 1 = 1 is impossible
    simp at hcd
    omega

private lemma one_mem : 1 ∈ Nat.factoredNumbers {2, 3} := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hd
  exact absurd (Nat.dvd_one.mp hd) hp.ne_one

private lemma two_mem : 2 ∈ Nat.factoredNumbers {2, 3} := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  simp [this]

private lemma three_mem : 3 ∈ Nat.factoredNumbers {2, 3} := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
  simp [this]

/-- Conversely, each of the four values really is a consecutive pair. -/
theorem consecutive_three_limit_converse (n : ℕ) (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 8) :
    n ∈ Nat.factoredNumbers {2, 3} ∧ n + 1 ∈ Nat.factoredNumbers {2, 3} := by
  have h4 : 4 ∈ Nat.factoredNumbers {2, 3} := Nat.mul_mem_factoredNumbers two_mem two_mem
  have h8 : 8 ∈ Nat.factoredNumbers {2, 3} := Nat.mul_mem_factoredNumbers two_mem h4
  have h9 : 9 ∈ Nat.factoredNumbers {2, 3} := Nat.mul_mem_factoredNumbers three_mem three_mem
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨one_mem, two_mem⟩
  · exact ⟨two_mem, three_mem⟩
  · exact ⟨three_mem, h4⟩
  · exact ⟨h8, h9⟩

/-- The 3-limit table, as a single equivalence. -/
theorem consecutive_three_limit_iff (n : ℕ) :
    (n ∈ Nat.factoredNumbers {2, 3} ∧ n + 1 ∈ Nat.factoredNumbers {2, 3}) ↔
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 8) :=
  ⟨fun h => consecutive_three_limit n h.1 h.2, consecutive_three_limit_converse n⟩

end ThreeLimit

#print axioms ThreeLimit.consecutive_three_limit
#print axioms ThreeLimit.consecutive_three_limit_iff
