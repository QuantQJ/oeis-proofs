import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Simproc.Factors

namespace Hasler

/-- Both positive neighbors have all their prime divisors at most p. -/
def SmoothNeighbors (p k : ℕ) : Prop :=
  0 < k ∧ ∀ q ∈ (k * (k + 1)).primeFactors, q ≤ p

/-- M. F. Hasler's bound in the Formula section of
[OEIS A002072](https://oeis.org/A002072), January 16, 2015.
For the nth prime p, n = π(p). Bounding every admissible k is equivalent
to bounding the largest such k, the sequence term a(n). -/
def Conjecture : Prop :=
  ∀ p : ℕ, p.Prime → p.primeCounting ≠ 4 →
    ∀ k : ℕ, SmoothNeighbors p k → p.primeCounting * k < 10 ^ p.primeCounting

/-- An admissible pair for the second prime is (8, 9). -/
theorem second_prime_example :
    SmoothNeighbors 3 8 ∧ Nat.primeCounting 3 * 8 < 10 ^ Nat.primeCounting 3 := by
  unfold SmoothNeighbors Nat.primeFactors
  rw [show 8 * (8 + 1) = 72 by decide,
      show Nat.primeFactorsList 72 = [2, 2, 2, 3, 3] by simp]
  decide

/-- The fourth prime really must be excepted. A single pair suffices to disprove
the version with the exception removed, independently of whether it is maximal. -/
theorem fourth_prime_exception :
    Nat.Prime 7 ∧ Nat.primeCounting 7 = 4 ∧ SmoothNeighbors 7 4374 ∧
    ¬ (Nat.primeCounting 7 * 4374 < 10 ^ Nat.primeCounting 7) := by
  unfold SmoothNeighbors Nat.primeFactors
  rw [show 4374 * (4374 + 1) = 19136250 by decide,
      show Nat.primeFactorsList 19136250 = [2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7] by simp]
  decide

/-- The first sequence term is exactly one. For any larger pair, the smallest
prime divisor of each neighbor would have to be two. -/
theorem smoothNeighbors_two_iff {k : ℕ} : SmoothNeighbors 2 k ↔ k = 1 := by
  constructor
  · rintro ⟨hk, hs⟩
    by_contra h
    have hk' : k + 1 ≠ 1 := by omega
    have nz := (Nat.mul_pos hk (Nat.succ_pos k)).ne'
    have even_of_factor (a : ℕ) (ha : a ≠ 1) (hd : a ∣ k * (k + 1)) : 2 ∣ a := by
      have hp := Nat.minFac_prime ha
      have hm := hp.mem_primeFactors ((Nat.minFac_dvd a).trans hd) nz
      have heq := le_antisymm (hs _ hm) hp.two_le
      simpa [heq] using Nat.minFac_dvd a
    have := even_of_factor k h (dvd_mul_right k (k + 1))
    have := even_of_factor (k + 1) hk' (dvd_mul_left (k + 1) k)
    omega
  · rintro rfl
    exact ⟨by decide, fun _ h => Nat.le_of_mem_primeFactors h⟩

/-- Once the inequality holds at one positive rank, it holds for the same
pair at every later rank. -/
theorem bound_at_larger_rank {n m k : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (h : n * k < 10 ^ n) : m * k < 10 ^ m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    have hk : k ≤ m * k := by
      simpa using (Nat.mul_le_mul_right k (show 1 ≤ m by omega))
    rw [Nat.succ_mul, pow_succ]
    omega

set_option maxRecDepth 8192 in
/-- On the tail, it suffices to check each pair at the larger of 101 and
the greatest prime divisor of its product. The left side is the research
worker's target, with one-based rank given by primeCounting. -/
theorem tail_iff_new_prime_pairs :
    (∀ p k : ℕ, p.Prime → 26 ≤ p.primeCounting → 0 < k →
      (∀ q : ℕ, q.Prime → q ∣ k * (k + 1) → q ≤ p) →
      p.primeCounting * k < 10 ^ p.primeCounting) ↔
    (∀ p k : ℕ, p.Prime → 101 ≤ p → SmoothNeighbors p k →
      (p = 101 ∨ p ∣ k * (k + 1)) → p.primeCounting * k < 10 ^ p.primeCounting) := by
  have rank : Nat.primeCounting 101 = 26 := by decide
  constructor
  · intro h p k hp h101 hs _
    apply h p k hp (rank ▸ Nat.monotone_primeCounting h101) hs.1
    intro q hq hd
    exact hs.2 _ (hq.mem_primeFactors hd (Nat.mul_pos hs.1 (Nat.succ_pos k)).ne')
  · intro h p k hp hn hk hs
    have h101 : 101 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 100 by omega)
      rw [show Nat.primeCounting 100 = 25 by decide] at hc
      omega
    let s := insert 101 (k * (k + 1)).primeFactors
    have hmem : 101 ∈ s := Finset.mem_insert_self ..
    let q := s.max' ⟨101, hmem⟩
    have lower : 101 ≤ q := s.le_max' _ hmem
    have member : q = 101 ∨ q ∈ (k * (k + 1)).primeFactors :=
      Finset.mem_insert.mp (s.max'_mem _)
    have facts : q.Prime ∧ q ≤ p ∧ (q = 101 ∨ q ∣ k * (k + 1)) := by
      rcases member with he | hf
      · rw [he]
        exact ⟨by decide, h101, Or.inl rfl⟩
      · have ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hf
        exact ⟨hq, hs q hq hd, Or.inr hd⟩
    have smooth : SmoothNeighbors q k :=
      ⟨hk, fun r hr => s.le_max' r (Finset.mem_insert_of_mem hr)⟩
    have positive := Nat.monotone_primeCounting lower
    rw [rank] at positive
    exact bound_at_larger_rank (by omega) (Nat.monotone_primeCounting facts.2.1)
      (h q k facts.1 lower smooth facts.2.2)

/-- Bertrand's postulate bounds the nth prime by two to its one-based rank. -/
private theorem prime_le_two_pow_rank {p : ℕ} (hp : p.Prime) : p ≤ 2 ^ p.primeCounting := by
  have nthBound (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 ^ (i + 1) := by
    induction i with
    | zero => simp [Nat.nth_prime_zero_eq_two]
    | succ i ih =>
      obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _
        (Nat.prime_nth_prime i).ne_zero
      have hnext : Nat.nth Nat.Prime (i + 1) ≤ q := by
        by_contra! h
        exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
      calc
        Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := hnext.trans hle
        _ ≤ 2 * 2 ^ (i + 1) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (i + 1 + 1) := by rw [pow_succ _ (i + 1), Nat.mul_comm]
  have h := nthBound (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at h
  simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ_eq_succ_count hp] using h

/-- At every tail rank, the entire interval through the cube of the cutoff
satisfies Hasler's inequality, regardless of smoothness. -/
theorem bound_through_prime_cube {p k : ℕ} (hp : p.Prime) (hn : 26 ≤ p.primeCounting)
    (hk : k ≤ p ^ 3) : p.primeCounting * k < 10 ^ p.primeCounting := by
  have margin (n : ℕ) (h : 26 ≤ n) : n * 8 ^ n < 10 ^ n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      calc
        (m + 1) * 8 ^ (m + 1) = (8 * (m + 1)) * 8 ^ m := by rw [pow_succ]; ring
        _ ≤ (10 * m) * 8 ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = (m * 8 ^ m) * 10 := by ring
        _ < 10 ^ m * 10 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ = 10 ^ (m + 1) := (pow_succ _ _).symm
  have cube : p ^ 3 ≤ 8 ^ p.primeCounting := calc
    p ^ 3 ≤ (2 ^ p.primeCounting) ^ 3 := Nat.pow_le_pow_left (prime_le_two_pow_rank hp) _
    _ = (2 ^ 3) ^ p.primeCounting := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 8 ^ p.primeCounting := rfl
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hk.trans cube)) (margin _ hn)

set_option maxRecDepth 8192 in
/-- The worker can restrict its remaining proof obligation to large pairs at
their first admissible tail prime. -/
theorem tail_iff_large_new_prime_pairs :
    (∀ p k : ℕ, p.Prime → 26 ≤ p.primeCounting → 0 < k →
      (∀ q : ℕ, q.Prime → q ∣ k * (k + 1) → q ≤ p) →
      p.primeCounting * k < 10 ^ p.primeCounting) ↔
    (∀ p k : ℕ, p.Prime → 101 ≤ p → SmoothNeighbors p k →
      (p = 101 ∨ p ∣ k * (k + 1)) → p ^ 3 < k →
      p.primeCounting * k < 10 ^ p.primeCounting) := by
  rw [tail_iff_new_prime_pairs]
  constructor
  · intro h p k hp h101 hs hf _
    exact h p k hp h101 hs hf
  · intro h p k hp h101 hs hf
    rcases le_or_gt k (p ^ 3) with hsmall | hlarge
    · apply bound_through_prime_cube hp _ hsmall
      exact le_trans (by decide : 26 ≤ Nat.primeCounting 101) (Nat.monotone_primeCounting h101)
    · exact h p k hp h101 hs hf hlarge

end Hasler
