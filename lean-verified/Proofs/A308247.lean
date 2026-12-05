/-
OEIS A308247: a(n) is the least integer not the difference of two prime(n)-smooth numbers
(offset 1; the example in the entry shows that "least integer" means least positive integer, and
that a(1) = 5 for differences of two powers of 2).

Statement proved here (`main`): every integer d with 1 <= d <= 158856 is the difference of two
17-smooth positive integers.  Since prime(7) = 17, this is the lower bound a(7) >= 158857.
It is proved outright, with no hypothesis: for d coprime to 2*3*5*7*11*13*17 a pair of 17-smooth
numbers with difference d is listed in A308247W1.lean ... A308247W6.lean and checked by the kernel;
the other d follow by multiplying a smaller difference by a prime <= 17.

NOT proved here: that 158857 is not such a difference (so a(7) = 158857 is not proved), and nothing
about a(n) for n >= 8.

A number is 17-smooth when all its prime factors are <= 17: Mathlib's `Nat.smoothNumbers 18`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic
import Proofs.A308247W1
import Proofs.A308247W2
import Proofs.A308247W3
import Proofs.A308247W4
import Proofs.A308247W5
import Proofs.A308247W6

namespace A308247
open Nat

/-- `d` is the difference of two positive integers all of whose prime factors are `< N`. -/
def IsDiff (N d : ℕ) : Prop := ∃ x ∈ smoothNumbers N, ∃ y ∈ smoothNumbers N, y + d = x

/-- Divide `m` by `p` as long as possible, at most `f` times. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m % p = 0 then strip p f (m / p) else m

theorem strip_spec (p : ℕ) : ∀ f m : ℕ, ∃ k, m = p ^ k * strip p f m := by
  intro f
  induction f with
  | zero => intro m; exact ⟨0, by simp [strip]⟩
  | succ f ih =>
    intro m
    unfold strip
    split_ifs with h
    · obtain ⟨k, hk⟩ := ih (m / p)
      refine ⟨k + 1, ?_⟩
      have h1 : m = p * (m / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
      calc m = p * (m / p) := h1
        _ = p * (p ^ k * strip p f (m / p)) := congrArg (fun t => p * t) hk
        _ = p ^ (k + 1) * strip p f (m / p) := by ring
    · exact ⟨0, by simp⟩

/-- Boolean test for 17-smoothness (numbers below 2^22). -/
def smoothB (m : ℕ) : Bool :=
  strip 17 22 (strip 13 22 (strip 11 22 (strip 7 22 (strip 5 22 (strip 3 22 (strip 2 22 m))))))
    == 1

theorem pow_mem {N p : ℕ} (hp : 0 < p) (hpN : p < N) : ∀ k, p ^ k ∈ smoothNumbers N := by
  intro k
  induction k with
  | zero => simpa using mem_smoothNumbers_of_lt (Nat.one_pos) (lt_of_le_of_lt hp hpN)
  | succ k ih => rw [pow_succ]; exact mul_mem_smoothNumbers ih (mem_smoothNumbers_of_lt hp hpN)

theorem smoothB_spec {m : ℕ} (h : smoothB m = true) : m ∈ smoothNumbers 18 := by
  unfold smoothB at h
  rw [beq_iff_eq] at h
  obtain ⟨k2, h2⟩ := strip_spec 2 22 m
  obtain ⟨k3, h3⟩ := strip_spec 3 22 (strip 2 22 m)
  obtain ⟨k5, h5⟩ := strip_spec 5 22 (strip 3 22 (strip 2 22 m))
  obtain ⟨k7, h7⟩ := strip_spec 7 22 (strip 5 22 (strip 3 22 (strip 2 22 m)))
  obtain ⟨k11, h11⟩ := strip_spec 11 22 (strip 7 22 (strip 5 22 (strip 3 22 (strip 2 22 m))))
  obtain ⟨k13, h13⟩ :=
    strip_spec 13 22 (strip 11 22 (strip 7 22 (strip 5 22 (strip 3 22 (strip 2 22 m)))))
  obtain ⟨k17, h17⟩ :=
    strip_spec 17 22 (strip 13 22 (strip 11 22 (strip 7 22 (strip 5 22 (strip 3 22 (strip 2 22 m))))))
  rw [h, mul_one] at h17
  rw [h17] at h13
  rw [h13] at h11
  rw [h11] at h7
  rw [h7] at h5
  rw [h5] at h3
  rw [h3] at h2
  rw [h2]
  have e2 := pow_mem (N := 18) (p := 2) (by norm_num) (by norm_num) k2
  have e3 := pow_mem (N := 18) (p := 3) (by norm_num) (by norm_num) k3
  have e5 := pow_mem (N := 18) (p := 5) (by norm_num) (by norm_num) k5
  have e7 := pow_mem (N := 18) (p := 7) (by norm_num) (by norm_num) k7
  have e11 := pow_mem (N := 18) (p := 11) (by norm_num) (by norm_num) k11
  have e13 := pow_mem (N := 18) (p := 13) (by norm_num) (by norm_num) k13
  have e17 := pow_mem (N := 18) (p := 17) (by norm_num) (by norm_num) k17
  exact mul_mem_smoothNumbers e2 (mul_mem_smoothNumbers e3 (mul_mem_smoothNumbers e5
    (mul_mem_smoothNumbers e7 (mul_mem_smoothNumbers e11 (mul_mem_smoothNumbers e13 e17)))))

/-- None of `k, k + 1, ..., k + n - 1` is coprime to 510510 = 2*3*5*7*11*13*17. -/
def noCop : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 => (Nat.gcd k 510510 != 1) && noCop (k + 1) n

theorem noCop_spec : ∀ n k : ℕ, noCop k n = true → ∀ j, k ≤ j → j < k + n → Nat.gcd j 510510 ≠ 1 := by
  intro n
  induction n with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    unfold noCop at h
    rw [Bool.and_eq_true, bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (k + 1) h.2 j hlt (by omega)

/-- The list is strictly increasing in its first component starting above `prev`, no integer
skipped is coprime to 510510, and each row `(d, y)` has `y` and `y + d` both 17-smooth. -/
def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, (d, y) :: rest =>
    decide (prev < d) && (noCop (prev + 1) (d - prev - 1) && (smoothB y && (smoothB (y + d)
      && chk d rest)))

/-- The first component of the last row (or `prev` for the empty list). -/
def lastD : ℕ → List (ℕ × ℕ) → ℕ
  | prev, [] => prev
  | _, (d, _) :: rest => lastD d rest

theorem chk_spec : ∀ (L : List (ℕ × ℕ)) (prev : ℕ), chk prev L = true →
    ∀ d, prev < d → d ≤ lastD prev L → Nat.Coprime d 510510 → IsDiff 18 d := by
  intro L
  induction L with
  | nil => intro prev _ d h1 h2 _; simp only [lastD] at h2; omega
  | cons r rest ih =>
    obtain ⟨d0, y⟩ := r
    intro prev h d h1 h2 hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt, hno, hy, hyd, hrest⟩ := h
    simp only [lastD] at h2
    rcases Nat.lt_trichotomy d d0 with hd | hd | hd
    · exact absurd hc (noCop_spec _ _ hno d (by omega) (by omega))
    · subst hd
      exact ⟨y + d, smoothB_spec hyd, y, smoothB_spec hy, rfl⟩
    · exact ih d0 hrest d hd h2 hc

theorem c1 : chk start1 W1 = true := by decide +kernel
theorem c2 : chk start2 W2 = true := by decide +kernel
theorem c3 : chk start3 W3 = true := by decide +kernel
theorem c4 : chk start4 W4 = true := by decide +kernel
theorem c5 : chk start5 W5 = true := by decide +kernel
theorem c6 : chk start6 W6 = true := by decide +kernel
theorem l1 : lastD start1 W1 = start2 := by decide +kernel
theorem l2 : lastD start2 W2 = start3 := by decide +kernel
theorem l3 : lastD start3 W3 = start4 := by decide +kernel
theorem l4 : lastD start4 W4 = start5 := by decide +kernel
theorem l5 : lastD start5 W5 = start6 := by decide +kernel
theorem l6 : lastD start6 W6 = 158849 := by decide +kernel
theorem s1 : start1 = 0 := by decide +kernel
theorem tail : noCop 158850 7 = true := by decide +kernel

/-- Every `d` with `1 ≤ d ≤ 158856` coprime to 510510 is a difference of two 17-smooth numbers. -/
theorem primitive (d : ℕ) (h0 : 0 < d) (h1 : d < 158857) (hc : Nat.Coprime d 510510) :
    IsDiff 18 d := by
  by_cases a1 : d ≤ start2
  · exact chk_spec W1 start1 c1 d (by rw [s1]; exact h0) (by rw [l1]; exact a1) hc
  by_cases a2 : d ≤ start3
  · exact chk_spec W2 start2 c2 d (by omega) (by rw [l2]; exact a2) hc
  by_cases a3 : d ≤ start4
  · exact chk_spec W3 start3 c3 d (by omega) (by rw [l3]; exact a3) hc
  by_cases a4 : d ≤ start5
  · exact chk_spec W4 start4 c4 d (by omega) (by rw [l4]; exact a4) hc
  by_cases a5 : d ≤ start6
  · exact chk_spec W5 start5 c5 d (by omega) (by rw [l5]; exact a5) hc
  by_cases a6 : d ≤ 158849
  · exact chk_spec W6 start6 c6 d (by omega) (by rw [l6]; exact a6) hc
  · exact absurd hc (noCop_spec 7 158850 tail d (by omega) (by omega))

theorem small_of_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ 510510) : p < 18 := by
  have e : (510510 : ℕ) = 2 * (3 * (5 * (7 * (11 * (13 * 17))))) := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

/-- Every integer `d` with `1 ≤ d ≤ 158856` is the difference of two 17-smooth positive integers;
hence A308247(7) ≥ 158857. -/
theorem main : ∀ d : ℕ, 0 < d → d < 158857 → IsDiff 18 d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h0 h1
    by_cases hc : Nat.Coprime d 510510
    · exact primitive d h0 h1 hc
    · have hg : Nat.gcd d 510510 ≠ 1 := hc
      have hp : (Nat.gcd d 510510).minFac.Prime := Nat.minFac_prime hg
      have hpd : (Nat.gcd d 510510).minFac ∣ d :=
        dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpP : (Nat.gcd d 510510).minFac ∣ 510510 :=
        dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      generalize (Nat.gcd d 510510).minFac = p at hp hpd hpP
      have hp18 := small_of_dvd hp hpP
      obtain ⟨e, rfl⟩ := hpd
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
      have hlt : e < p * e := by
        have := Nat.mul_lt_mul_of_lt_of_le hp.one_lt (le_refl e) he0
        simpa using this
      obtain ⟨x, hx, y, hy, hxy⟩ := ih e hlt he0 (by omega)
      have hps : p ∈ smoothNumbers 18 := mem_smoothNumbers_of_lt hp.pos hp18
      exact ⟨p * x, mul_mem_smoothNumbers hps hx, p * y, mul_mem_smoothNumbers hps hy, by
        rw [← hxy]; ring⟩

#print axioms A308247.main
end A308247
