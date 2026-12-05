/-
Reduction of consecutive smooth numbers to bounded Pell equations.

This file formalizes Section 4 of "Unconditional Completeness Certificates for Consecutive
Smooth Numbers" (Zenodo record 24842341).

For a finite set `S` of primes, `smoothPairs S` is the set `T(S)` of positive integers `k`
such that `k` and `k + 1` have all their prime factors in `S`.

Main results:

* `sqfreePart_mul_sq`, `squarefree_sqfreePart`: every positive `n` is `sqfreePart n * sqrtPart n ^ 2`
  with `sqfreePart n` squarefree.
* `pellSolution`, `smoothPair_pell`: every `k ∈ T(S)` gives the solution
  `X = 2k + 1`, `Y = 2 * sqrtPart (k (k + 1))` of `X ^ 2 - D * Y ^ 2 = 1`, where
  `D = sqfreePart (k (k + 1))` is squarefree, larger than `1`, and a product of a nonempty
  subset of `S`.
* `exists_fundamental_forall_pos_eq_pow`: all positive solutions are positive powers of the
  fundamental solution (from `Mathlib.NumberTheory.Pell`).
* `y_dvd_y_pow`: the ordinate of a solution divides the ordinate of each of its powers.
* `ordinate_rejection`: if the fundamental ordinate has a prime factor outside `S`, the equation
  has no solution with `X = 2k + 1`, `k ∈ T(S)`.
* `bounded_exhaustion` (Proposition 2): the bounded Pell enumeration `pellEnumeration S C`
  is exactly `T(S) ∩ [1, C)`.
-/
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace Smooth139

open Finset

/-! ### Smooth pairs -/

/-- `T(S)`: the positive integers `k` such that `k` and `k + 1` are both `S`-smooth. -/
def smoothPairs (S : Finset ℕ) : Set ℕ :=
  {k | k ∈ Nat.factoredNumbers S ∧ k + 1 ∈ Nat.factoredNumbers S}

lemma mem_smoothPairs {S : Finset ℕ} {k : ℕ} :
    k ∈ smoothPairs S ↔ k ∈ Nat.factoredNumbers S ∧ k + 1 ∈ Nat.factoredNumbers S := Iff.rfl

lemma pos_of_mem_smoothPairs {S : Finset ℕ} {k : ℕ} (hk : k ∈ smoothPairs S) : 0 < k :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hk.1)

/-- A prime dividing an `S`-smooth number lies in `S`. -/
lemma mem_of_prime_dvd_factoredNumbers {S : Finset ℕ} {m q : ℕ}
    (hm : m ∈ Nat.factoredNumbers S) (hq : q.Prime) (hqm : q ∣ m) : q ∈ S :=
  (Nat.mem_factoredNumbers'.mp hm) q hq hqm

/-! ### Squarefree part -/

/-- The squarefree part of `n`: the product of the primes of odd exponent in `n`. -/
def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

/-- The cofactor of the squarefree part: `n = sqfreePart n * sqrtPart n ^ 2`. -/
def sqrtPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

lemma sqfreePart_mul_sq {n : ℕ} (hn : n ≠ 0) : sqfreePart n * sqrtPart n ^ 2 = n := by
  have h1 : sqfreePart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    unfold sqfreePart
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases Nat.even_or_odd (n.factorization p) with h | h
    · simp [Nat.not_odd_iff_even.mpr h, Nat.even_iff.mp h]
    · simp [h, Nat.odd_iff.mp h]
  rw [h1, sqrtPart, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma squarefree_sqfreePart (n : ℕ) : Squarefree (sqfreePart n) := by
  unfold sqfreePart
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp => ?_
  · have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hp' hq').mpr hpq)
  · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime.squarefree

lemma sqrtPart_pos (n : ℕ) : 0 < sqrtPart n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma sqfreePart_pos (n : ℕ) : 0 < sqfreePart n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The product of two consecutive positive integers is not a perfect square. -/
lemma not_isSquare_mul_succ {k : ℕ} (hk : 0 < k) : ¬ IsSquare (k * (k + 1)) := by
  rintro ⟨r, hr⟩
  have h1 : k < r := by
    by_contra h
    have : r * r ≤ k * k := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h)
    nlinarith
  have h2 : r < k + 1 := by
    by_contra h
    have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h)
    nlinarith
  omega

/-- The squarefree part of `k (k + 1)` exceeds `1`. -/
lemma one_lt_sqfreePart_mul_succ {k : ℕ} (hk : 0 < k) : 1 < sqfreePart (k * (k + 1)) := by
  have hne : k * (k + 1) ≠ 0 := by positivity
  have hpos := sqfreePart_pos (k * (k + 1))
  by_contra h
  have h1 : sqfreePart (k * (k + 1)) = 1 := by omega
  have := sqfreePart_mul_sq hne
  rw [h1, one_mul] at this
  exact not_isSquare_mul_succ hk ⟨sqrtPart (k * (k + 1)), this.symm.trans (sq _)⟩

/-- A squarefree natural number larger than `1` is not a square, also as an integer. -/
lemma not_isSquare_int_of_squarefree {D : ℕ} (hD : Squarefree D) (h1 : 1 < D) :
    ¬ IsSquare (D : ℤ) := by
  rw [Int.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have hu : IsUnit r := hD r ⟨1, by rw [hr, mul_one]⟩
  rw [Nat.isUnit_iff] at hu
  subst hu
  omega

/-! ### The Pell solution attached to a pair -/

/-- The discriminant attached to `k`: the squarefree part of `k (k + 1)`. -/
def pellD (k : ℕ) : ℕ := sqfreePart (k * (k + 1))

/-- The subset of primes whose product is `pellD k`. -/
def pellSupport (k : ℕ) : Finset ℕ :=
  (k * (k + 1)).primeFactors.filter (fun p => Odd ((k * (k + 1)).factorization p))

lemma pellD_eq_prod (k : ℕ) : pellD k = ∏ p ∈ pellSupport k, p := rfl

lemma pell_identity (k : ℕ) (hk : 0 < k) :
    ((2 * k + 1 : ℕ) : ℤ) ^ 2 - (pellD k : ℤ) * ((2 * sqrtPart (k * (k + 1)) : ℕ) : ℤ) ^ 2 = 1 := by
  have hne : k * (k + 1) ≠ 0 := by positivity
  have h := sqfreePart_mul_sq hne
  have h' : (pellD k : ℤ) * (sqrtPart (k * (k + 1)) : ℤ) ^ 2 = (k : ℤ) * (k + 1) := by
    unfold pellD
    exact_mod_cast h
  push_cast
  linear_combination (-4 : ℤ) * h'

/-- The solution `(X, Y) = (2k + 1, 2 * sqrtPart (k (k + 1)))` of `X ^ 2 - D * Y ^ 2 = 1`,
`D = pellD k`. -/
def pellSolution (k : ℕ) (hk : 0 < k) : Pell.Solution₁ (pellD k : ℤ) :=
  Pell.Solution₁.mk ((2 * k + 1 : ℕ) : ℤ) ((2 * sqrtPart (k * (k + 1)) : ℕ) : ℤ)
    (pell_identity k hk)

@[simp] lemma pellSolution_x (k : ℕ) (hk : 0 < k) :
    (pellSolution k hk).x = ((2 * k + 1 : ℕ) : ℤ) := Pell.Solution₁.x_mk _ _ _

@[simp] lemma pellSolution_y (k : ℕ) (hk : 0 < k) :
    (pellSolution k hk).y = ((2 * sqrtPart (k * (k + 1)) : ℕ) : ℤ) := Pell.Solution₁.y_mk _ _ _

lemma pellSupport_subset {S : Finset ℕ} {k : ℕ} (hk : k ∈ smoothPairs S) : pellSupport k ⊆ S := by
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).1
  have hprime := Nat.prime_of_mem_primeFactors hp'
  rcases (hprime.dvd_mul).mp (Nat.dvd_of_mem_primeFactors hp') with h | h
  · exact mem_of_prime_dvd_factoredNumbers hk.1 hprime h
  · exact mem_of_prime_dvd_factoredNumbers hk.2 hprime h

lemma pellSupport_nonempty {k : ℕ} (hk : 0 < k) : (pellSupport k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := one_lt_sqfreePart_mul_succ hk
  have h1 : sqfreePart (k * (k + 1)) = 1 := by
    change ∏ p ∈ pellSupport k, p = 1
    rw [h, Finset.prod_empty]
  omega

/-- **Section 4, forward direction.** Every `k ∈ T(S)` arises from a positive solution of
`X ^ 2 - D * Y ^ 2 = 1` with `X = 2k + 1` odd, where `D > 1` is squarefree and is the product of
a nonempty subset of `S`. -/
theorem smoothPair_pell {S : Finset ℕ} {k : ℕ} (hk : k ∈ smoothPairs S) :
    1 < pellD k ∧ Squarefree (pellD k) ∧ ¬ IsSquare (pellD k : ℤ) ∧
      (∃ A : Finset ℕ, A ⊆ S ∧ A.Nonempty ∧ pellD k = ∏ p ∈ A, p) ∧
      (pellSolution k (pos_of_mem_smoothPairs hk)).x = 2 * (k : ℤ) + 1 ∧
      Odd (pellSolution k (pos_of_mem_smoothPairs hk)).x ∧
      0 < (pellSolution k (pos_of_mem_smoothPairs hk)).y := by
  have hpos := pos_of_mem_smoothPairs hk
  have h1 := one_lt_sqfreePart_mul_succ hpos
  have hsq := squarefree_sqfreePart (k * (k + 1))
  refine ⟨h1, hsq, not_isSquare_int_of_squarefree hsq h1,
    ⟨pellSupport k, pellSupport_subset hk, pellSupport_nonempty hpos, rfl⟩, ?_, ?_, ?_⟩
  · simp
  · rw [pellSolution_x]
    exact ⟨k, by push_cast; ring⟩
  · rw [pellSolution_y]
    have := sqrtPart_pos (k * (k + 1))
    exact_mod_cast Nat.mul_pos two_pos this

/-! ### Powers of the fundamental solution -/

/-- For a positive nonsquare `d`, there is a fundamental solution, and every positive solution
of `x ^ 2 - d * y ^ 2 = 1` is a positive power of it. -/
theorem exists_fundamental_forall_pos_eq_pow {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d) :
    ∃ a₁ : Pell.Solution₁ d, Pell.IsFundamental a₁ ∧
      ∀ a : Pell.Solution₁ d, 0 < a.x → 0 < a.y → ∃ n : ℕ, 0 < n ∧ a = a₁ ^ n := by
  obtain ⟨a₁, h₁⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hsq
  refine ⟨a₁, h₁, fun a hx hy => ?_⟩
  obtain ⟨n, hn⟩ := h₁.eq_pow_of_nonneg hx hy.le
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
  rintro rfl
  rw [pow_zero] at hn
  rw [hn, Pell.Solution₁.y_one] at hy
  exact lt_irrefl _ hy

/-- The fundamental solution is unique. -/
theorem fundamental_unique {d : ℤ} {a b : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (hb : Pell.IsFundamental b) : a = b := ha.subsingleton hb

/-- The step `(u, v) ↦ (x u + d y v, x v + y u)` generating the powers: abscissa. -/
theorem pow_succ_x {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    (a ^ (n + 1)).x = a.x * (a ^ n).x + d * (a.y * (a ^ n).y) := by
  rw [pow_succ', Pell.Solution₁.x_mul]

/-- The step `(u, v) ↦ (x u + d y v, x v + y u)` generating the powers: ordinate. -/
theorem pow_succ_y {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    (a ^ (n + 1)).y = a.x * (a ^ n).y + a.y * (a ^ n).x := by
  rw [pow_succ', Pell.Solution₁.y_mul]

/-- The ordinate of a solution divides the ordinate of every power. -/
theorem y_dvd_y_pow {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) : a.y ∣ (a ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_y]
    exact dvd_add (Dvd.dvd.mul_left ih _) (Dvd.intro _ rfl)

/-! ### Ordinates of solutions coming from smooth pairs -/

/-- If `X ^ 2 - d * Y ^ 2 = 1` with `X = 2k + 1` and `k ∈ T(S)`, `2 ∈ S`, then every prime
factor of `Y` lies in `S`. -/
theorem prime_dvd_y_mem {S : Finset ℕ} (h2 : 2 ∈ S) {k : ℕ} (hk : k ∈ smoothPairs S) {d : ℤ}
    (a : Pell.Solution₁ d) (hx : a.x = 2 * (k : ℤ) + 1) {q : ℕ} (hq : q.Prime)
    (hqy : (q : ℤ) ∣ a.y) : q ∈ S := by
  have h1 : (q : ℤ) ∣ d * a.y ^ 2 := Dvd.dvd.mul_left (Dvd.dvd.pow hqy two_ne_zero) _
  rw [a.prop_y, hx] at h1
  have h2' : (q : ℤ) ∣ ((4 * (k * (k + 1)) : ℕ) : ℤ) := by
    have : ((4 * (k * (k + 1)) : ℕ) : ℤ) = (2 * (k : ℤ) + 1) ^ 2 - 1 := by push_cast; ring
    rw [this]; exact h1
  have h3 : q ∣ 4 * (k * (k + 1)) := Int.natCast_dvd_natCast.mp h2'
  rcases (hq.dvd_mul).mp h3 with h | h
  · have : q ∣ 2 := by
      have : q ∣ 2 ^ 2 := by norm_num; exact h
      exact hq.dvd_of_dvd_pow this
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this]
    exact h2
  · rcases (hq.dvd_mul).mp h with h | h
    · exact mem_of_prime_dvd_factoredNumbers hk.1 hq h
    · exact mem_of_prime_dvd_factoredNumbers hk.2 hq h

/-- Every solution with abscissa `2k + 1 > 1` and nonnegative ordinate is a positive power of
the fundamental solution, whose ordinate therefore divides its ordinate. -/
theorem fundamental_y_dvd {d : ℤ} {a₁ : Pell.Solution₁ d} (h₁ : Pell.IsFundamental a₁)
    (a : Pell.Solution₁ d) (hx : 0 < a.x) : a₁.y ∣ a.y := by
  rcases le_or_gt 0 a.y with hy | hy
  · obtain ⟨n, rfl⟩ := h₁.eq_pow_of_nonneg hx hy
    exact y_dvd_y_pow a₁ n
  · have hx' : 0 < (a⁻¹).x := by rw [Pell.Solution₁.x_inv]; exact hx
    have hy' : 0 ≤ (a⁻¹).y := by rw [Pell.Solution₁.y_inv]; omega
    obtain ⟨n, hn⟩ := h₁.eq_pow_of_nonneg hx' hy'
    have := y_dvd_y_pow a₁ n
    rw [← hn, Pell.Solution₁.y_inv] at this
    exact (dvd_neg).mp this

/-- **Ordinate rejection criterion.** If the ordinate of the fundamental solution of
`x ^ 2 - d * y ^ 2 = 1` has a prime factor outside `S`, then no solution of this equation has
abscissa `2k + 1` with `k ∈ T(S)`. -/
theorem ordinate_rejection {S : Finset ℕ} (h2 : 2 ∈ S) {d : ℤ} {a₁ : Pell.Solution₁ d}
    (h₁ : Pell.IsFundamental a₁) {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (hqy : (q : ℤ) ∣ a₁.y)
    {k : ℕ} (hk : k ∈ smoothPairs S) (a : Pell.Solution₁ d) : a.x ≠ 2 * (k : ℤ) + 1 := by
  intro hx
  have hpos : 0 < a.x := by rw [hx]; positivity
  exact hqS (prime_dvd_y_mem h2 hk a hx hq (hqy.trans (fundamental_y_dvd h₁ a hpos)))

/-! ### Proposition 2: bounded exhaustion -/

/-- The output of the bounded Pell enumeration with cutoff `C`: run over every nonempty subset
`A ⊆ S` with product `D`; take the fundamental solution of `x ^ 2 - D * y ^ 2 = 1` when its
abscissa is at most `2C + 1` and its ordinate has all prime factors in `S`; run over its positive
powers; keep `k = (x - 1) / 2` when `1 ≤ k < C` and both `k` and `k + 1` pass the smoothness
test. -/
def pellEnumeration (S : Finset ℕ) (C : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A ⊆ S ∧ A.Nonempty ∧
      ∃ a₁ : Pell.Solution₁ ((∏ p ∈ A, p : ℕ) : ℤ), Pell.IsFundamental a₁ ∧
        a₁.x ≤ 2 * (C : ℤ) + 1 ∧
        (∀ q : ℕ, q.Prime → (q : ℤ) ∣ a₁.y → q ∈ S) ∧
        ∃ n : ℕ, 0 < n ∧ (a₁ ^ n).x = 2 * (k : ℤ) + 1 ∧ 1 ≤ k ∧ k < C ∧
          k ∈ Nat.factoredNumbers S ∧ k + 1 ∈ Nat.factoredNumbers S}

/-- **Proposition 2 (bounded exhaustion).** The bounded Pell enumeration produces exactly
`T(S) ∩ [1, C)`. -/
theorem bounded_exhaustion {S : Finset ℕ} (h2 : 2 ∈ S) (C : ℕ) :
    pellEnumeration S C = smoothPairs S ∩ Set.Iio C := by
  ext k
  constructor
  · rintro ⟨A, -, -, a₁, -, -, -, n, -, -, -, hkC, hk, hk1⟩
    exact ⟨⟨hk, hk1⟩, hkC⟩
  · rintro ⟨hk, hkC⟩
    have hkC : k < C := hkC
    have hpos := pos_of_mem_smoothPairs hk
    obtain ⟨h1, hsqf, hnsq, -, hx, -, hy⟩ := smoothPair_pell hk
    have hd : (0 : ℤ) < (pellD k : ℤ) := by exact_mod_cast (by omega : 0 < pellD k)
    obtain ⟨a₁, h₁, hpow⟩ := exists_fundamental_forall_pos_eq_pow hd hnsq
    have hxpos : 0 < (pellSolution k hpos).x := by rw [hx]; positivity
    obtain ⟨n, hn, han⟩ := hpow (pellSolution k hpos) hxpos hy
    refine ⟨pellSupport k, pellSupport_subset hk, pellSupport_nonempty hpos, a₁, h₁, ?_, ?_,
      n, hn, ?_, hpos, hkC, hk.1, hk.2⟩
    · have hle := h₁.x_le_x (a := pellSolution k hpos) (by rw [hx]; omega)
      have hkC' : (k : ℤ) < C := by exact_mod_cast hkC
      calc a₁.x ≤ (pellSolution k hpos).x := hle
        _ = 2 * (k : ℤ) + 1 := hx
        _ ≤ 2 * (C : ℤ) + 1 := by omega
    · intro q hq hqy
      exact prime_dvd_y_mem h2 hk (pellSolution k hpos) hx hq
        (hqy.trans (fundamental_y_dvd h₁ _ hxpos))
    · rw [← hx]
      exact (congrArg Pell.Solution₁.x han).symm

end Smooth139

#print axioms Smooth139.smoothPair_pell
#print axioms Smooth139.exists_fundamental_forall_pos_eq_pow
#print axioms Smooth139.y_dvd_y_pow
#print axioms Smooth139.ordinate_rejection
#print axioms Smooth139.bounded_exhaustion
