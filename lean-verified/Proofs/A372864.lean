/-
OEIS A372864: Numbers k such that A372720(k) = 0, where A372720(k) = tau(k) - A008479(k),
tau(k) is the number of divisors of k and A008479(k) is the number of m <= k with the same set
of prime divisors as k.

Statements of the comment proved here:
* `main`: for primes p < q and b >= 1, p*q^b is a term exactly when b = 2 and p^4 < q < p^5, or
  b = 4 and q^3 < p^4.
* `infinite`: the sequence is infinite (by Bertrand's postulate, which is in Mathlib).
Both are proved outright, with no hypothesis.

NOT proved here (the other parts of the queued comment): the classification of the terms in which
every prime factor occurs at least four times; the list of cubeful terms; the bound of six distinct
prime divisors for squareful terms and its example.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A372864
open Finset

/-- A008479(n): the number of `m` with `1 ≤ m ≤ n` that have the same prime divisors as `n`. -/
def f (n : ℕ) : ℕ := ((Icc 1 n).filter (fun m => m.primeFactors = n.primeFactors)).card

/-- `n` is a term of A372864: `n ≥ 1` and tau(n) - A008479(n) = 0. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ n.divisors.card = f n

/-- The sum of `floor(log_p(q^r))` for `r = 0, ..., b - 1`. -/
def g (p q b : ℕ) : ℕ := ∑ r ∈ range b, Nat.log p (q ^ r)

variable {p q : ℕ}

theorem fact_p (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a c : ℕ) :
    (p ^ a * q ^ c).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow]
  simp [Finsupp.single_apply, hpq.symm]

theorem fact_q (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a c : ℕ) :
    (p ^ a * q ^ c).factorization q = c := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow]
  simp [Finsupp.single_apply, hpq]

theorem primeFactors_pq (hp : p.Prime) (hq : q.Prime) (a c : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (p ^ a * q ^ c).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow _ ha, Nat.primeFactors_pow _ hc, hp.primeFactors, hq.primeFactors]
  exact (Finset.insert_eq p {q}).symm

/-- A008479(p q^b) = b + sum of floor(log_p(q^r)), r < b. -/
theorem f_eq (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (b : ℕ) (hb : 0 < b) :
    f (p * q ^ b) = b + g p q b := by
  have hne : p ≠ q := hpq.ne
  have hpf : (p * q ^ b).primeFactors = {p, q} := by
    simpa using primeFactors_pq hp hq 1 b one_ne_zero hb.ne'
  have hT : (∑ j ∈ range b, (Nat.log p (q ^ (b - 1 - j)) + 1)) = b + g p q b := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, add_comm]
    congr 1
    exact sum_range_reflect (fun r => Nat.log p (q ^ r)) b
  have hcard : ((range b).sigma (fun j => range (Nat.log p (q ^ (b - 1 - j)) + 1))).card
      = b + g p q b := by
    rw [card_sigma]
    simp only [card_range]
    exact hT
  unfold f
  rw [hpf, ← hcard]
  symm
  apply card_bij (fun x _ => p ^ (x.2 + 1) * q ^ (x.1 + 1))
  · rintro ⟨j, i⟩ hx
    simp only [mem_sigma, mem_range] at hx
    obtain ⟨hj, hi⟩ := hx
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _), ?_⟩,
      primeFactors_pq hp hq _ _ (Nat.succ_ne_zero i) (Nat.succ_ne_zero j)⟩
    have h1 : p ^ i ≤ q ^ (b - 1 - j) :=
      Nat.pow_le_of_le_log (pow_ne_zero _ hq.ne_zero) (Nat.lt_succ_iff.mp hi)
    calc p ^ (i + 1) * q ^ (j + 1) = p * (p ^ i * q ^ (j + 1)) := by ring
      _ ≤ p * (q ^ (b - 1 - j) * q ^ (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = p * q ^ b := by rw [← pow_add]; congr 2; omega
  · rintro ⟨j, i⟩ _ ⟨j', i'⟩ _ h
    have h1 := congrArg (fun m => m.factorization p) h
    have h2 := congrArg (fun m => m.factorization q) h
    simp only [fact_p hp hq hne, fact_q hp hq hne] at h1 h2
    obtain rfl : j = j' := by omega
    obtain rfl : i = i' := by omega
    rfl
  · intro m hm
    rw [mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmle⟩, hmpf⟩ := hm
    have hm0 : m ≠ 0 := by omega
    have hmeq : m = p ^ (m.factorization p) * q ^ (m.factorization q) := by
      have h := Nat.prod_factorization_pow_eq_self hm0
      rw [Nat.prod_factorization_eq_prod_primeFactors, hmpf, prod_pair hne] at h
      exact h.symm
    have hpm : p ∈ m.primeFactors := by rw [hmpf]; simp
    have hqm : q ∈ m.primeFactors := by rw [hmpf]; simp
    have ha : 1 ≤ m.factorization p :=
      hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hpm)
    have hc : 1 ≤ m.factorization q :=
      hq.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hqm)
    generalize m.factorization p = a at hmeq ha
    generalize m.factorization q = c at hmeq hc
    have hcb : c ≤ b := by
      by_contra hcon
      push_neg at hcon
      have h1 : p * q ^ b < p * q ^ c :=
        (Nat.mul_lt_mul_left hp.pos).mpr (Nat.pow_lt_pow_right hq.one_lt hcon)
      have h2 : p * q ^ c ≤ p ^ a * q ^ c :=
        Nat.mul_le_mul_right _ (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha)
      rw [← hmeq] at h2
      omega
    have hpa : p ^ (a - 1) ≤ q ^ (b - c) := by
      have h3 : p ^ a * q ^ c ≤ p * q ^ b := hmeq ▸ hmle
      have h4 : p * q ^ b = p * q ^ (b - c) * q ^ c := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      have h5 : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h4, h5] at h3
      have h6 := Nat.le_of_mul_le_mul_right h3 (pow_pos hq.pos c)
      exact Nat.le_of_mul_le_mul_left h6 hp.pos
    refine ⟨⟨c - 1, a - 1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      refine ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt ?_)⟩
      rw [show b - 1 - (c - 1) = b - c by omega]
      exact hpa
    · show p ^ (a - 1 + 1) * q ^ (c - 1 + 1) = m
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hc]
      exact hmeq.symm

/-- tau(p q^b) = 2 (b + 1). -/
theorem tau_eq (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (b : ℕ) :
    (p * q ^ b).divisors.card = 2 * (b + 1) := by
  have h1 : p.divisors.card = 2 := by rw [hp.divisors, card_pair hp.one_lt.ne]
  have h2 : (q ^ b).divisors.card = b + 1 := by
    rw [Nat.divisors_prime_pow hq, card_map, card_range]
  rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_right b ((Nat.coprime_primes hp hq).mpr hne)),
    h1, h2]

theorem L_ge (hp1 : 1 < p) (hpq : p ≤ q) (r : ℕ) : r ≤ Nat.log p (q ^ r) :=
  Nat.le_log_of_pow_le hp1 (Nat.pow_le_pow_left hpq r)

theorem g_big (hp1 : 1 < p) (hpq : p ≤ q) : ∀ b, 5 ≤ b → b + 2 < g p q b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    have h1 := L_ge hp1 hpq 1
    have h2 := L_ge hp1 hpq 2
    have h3 := L_ge hp1 hpq 3
    have h4 := L_ge hp1 hpq 4
    simp only [g, sum_range_succ, sum_range_zero]
    omega
  | succ b hb ih =>
    have h := L_ge hp1 hpq b
    have e : g p q (b + 1) = g p q b + Nat.log p (q ^ b) := by simp [g, sum_range_succ]
    omega

theorem g1 : g p q 1 = 0 := by simp [g]
theorem g2 : g p q 2 = Nat.log p q := by simp [g, sum_range_succ]
theorem g3 : g p q 3 = Nat.log p q + Nat.log p (q ^ 2) := by simp [g, sum_range_succ]
theorem g4 : g p q 4 = Nat.log p q + Nat.log p (q ^ 2) + Nat.log p (q ^ 3) := by
  simp [g, sum_range_succ]

theorem case2 (hp : p.Prime) (hq : q.Prime) : Nat.log p q = 4 ↔ p ^ 4 < q ∧ q < p ^ 5 := by
  rw [Nat.log_eq_iff (Or.inl (by norm_num))]
  have hne : q ≠ p ^ 4 := fun h => Nat.Prime.not_prime_pow (x := p) (n := 4) (by norm_num) (h ▸ hq)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.le, h2⟩

theorem case3 (hp : p.Prime) (hq : q.Prime) : Nat.log p q + Nat.log p (q ^ 2) ≠ 5 := by
  have hp1 := hp.one_lt
  have hk1 : p ^ Nat.log p q ≤ q := Nat.pow_log_le_self p hq.ne_zero
  have hk2 : q < p ^ (Nat.log p q + 1) := Nat.lt_pow_succ_log_self hp1 q
  have lo : 2 * Nat.log p q ≤ Nat.log p (q ^ 2) := by
    apply Nat.le_log_of_pow_le hp1
    calc p ^ (2 * Nat.log p q) = (p ^ Nat.log p q) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hk1 2
  have hi : Nat.log p (q ^ 2) < 2 * Nat.log p q + 2 := by
    apply Nat.log_lt_of_lt_pow (pow_ne_zero _ hq.ne_zero)
    calc q ^ 2 < (p ^ (Nat.log p q + 1)) ^ 2 := Nat.pow_lt_pow_left hk2 (by norm_num)
      _ = p ^ (2 * Nat.log p q + 2) := by rw [← pow_mul]; congr 1; ring
  omega

theorem case4 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Nat.log p q + Nat.log p (q ^ 2) + Nat.log p (q ^ 3) = 6 ↔ q ^ 3 < p ^ 4 := by
  have hp1 := hp.one_lt
  have l1 := L_ge hp1 hpq.le 1
  have l2 := L_ge hp1 hpq.le 2
  have l3 := L_ge hp1 hpq.le 3
  rw [pow_one] at l1
  constructor
  · intro h
    have h3 : Nat.log p (q ^ 3) = 3 := by omega
    have := Nat.lt_pow_succ_log_self hp1 (q ^ 3)
    rwa [h3] at this
  · intro h
    have u3 : Nat.log p (q ^ 3) < 4 := Nat.log_lt_of_lt_pow (pow_ne_zero _ hq.ne_zero) h
    have u2 : Nat.log p (q ^ 2) < 3 := by
      by_contra hcon
      push_neg at hcon
      have h1 : p ^ 3 ≤ q ^ 2 := Nat.pow_le_of_le_log (pow_ne_zero _ hq.ne_zero) hcon
      have h2 : p ^ 9 ≤ q ^ 6 := by
        calc p ^ 9 = (p ^ 3) ^ 3 := by rw [← pow_mul]
          _ ≤ (q ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
          _ = q ^ 6 := by rw [← pow_mul]
      have h3 : q ^ 6 < p ^ 8 := by
        calc q ^ 6 = (q ^ 3) ^ 2 := by rw [← pow_mul]
          _ < (p ^ 4) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
          _ = p ^ 8 := by rw [← pow_mul]
      have h4 : p ^ 8 ≤ p ^ 9 := Nat.pow_le_pow_right hp.pos (by norm_num)
      omega
    have u1 : Nat.log p q < 2 := by
      by_contra hcon
      push_neg at hcon
      have h1 : p ^ 2 ≤ q := Nat.pow_le_of_le_log hq.ne_zero hcon
      have h2 : p ^ 6 ≤ q ^ 3 := by
        calc p ^ 6 = (p ^ 2) ^ 3 := by rw [← pow_mul]
          _ ≤ q ^ 3 := Nat.pow_le_pow_left h1 3
      have h4 : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp.pos (by norm_num)
      omega
    omega

/-- For primes `p < q` and `b ≥ 1`: `p * q ^ b` is a term of A372864 if and only if
`b = 2` and `p ^ 4 < q < p ^ 5`, or `b = 4` and `q ^ 3 < p ^ 4`. -/
theorem main (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (b : ℕ) (hb : 0 < b) :
    IsTerm (p * q ^ b) ↔ (b = 2 ∧ p ^ 4 < q ∧ q < p ^ 5) ∨ (b = 4 ∧ q ^ 3 < p ^ 4) := by
  have hpos : 0 < p * q ^ b := Nat.mul_pos hp.pos (pow_pos hq.pos b)
  have key : IsTerm (p * q ^ b) ↔ g p q b = b + 2 := by
    unfold IsTerm
    rw [tau_eq hp hq hpq.ne, f_eq hp hq hpq b hb]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨hpos, by omega⟩
  rw [key]
  by_cases hbig : 5 ≤ b
  · have := g_big hp.one_lt hpq.le b hbig
    constructor
    · intro h; omega
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · push_neg at hbig
    interval_cases b
    · rw [g1]; simp
    · rw [g2]
      have := case2 hp hq
      constructor
      · intro h; exact Or.inl ⟨rfl, this.mp h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact this.mpr h
        · omega
    · rw [g3]
      have := case3 hp hq
      constructor
      · intro h; exact absurd h this
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
    · rw [g4]
      have := case4 hp hq hpq
      constructor
      · intro h; exact Or.inr ⟨rfl, this.mp h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · omega
        · exact this.mpr h

/-- The sequence is infinite. -/
theorem infinite : {n : ℕ | IsTerm n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (p ^ 4) (pow_ne_zero _ hp.ne_zero)
  have hp4 : p ≤ p ^ 4 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by norm_num)
  have hpq : p < q := lt_of_le_of_lt hp4 hq1
  have hq5 : q < p ^ 5 := by
    have h5 : 2 * p ^ 4 ≤ p ^ 5 := by
      rw [pow_succ p 4, mul_comm]
      exact Nat.mul_le_mul_left _ hp.two_le
    have hne : q ≠ p ^ 5 :=
      fun h => Nat.Prime.not_prime_pow (x := p) (n := 5) (by norm_num) (h ▸ hq)
    omega
  refine ⟨p * q ^ 2, (main hp hq hpq 2 (by norm_num)).mpr (Or.inl ⟨rfl, hq1, hq5⟩), ?_⟩
  have hq2pos : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq.pos
  calc N < p := by omega
    _ = p * 1 := (mul_one p).symm
    _ ≤ p * q ^ 2 := Nat.mul_le_mul_left _ hq2pos

#print axioms A372864.main
#print axioms A372864.infinite
end A372864
