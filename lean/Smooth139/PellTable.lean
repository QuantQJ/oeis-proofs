/-
A checkable table that determines `T(S)` for a finite set `S` of primes containing `2`, with no
height bound: the index of each power of a fundamental solution is bounded by Størmer's theorem
(file `Stormer`).

For each `D > 1` dividing `P = ∏_{p ∈ S} p`, a row records the fundamental solution `(x, y)` of
`X ^ 2 - D * Y ^ 2 = 1`, a number `V` used to verify that it is fundamental, and numbers `t`, `M`
with `P ∣ D * t` and `t` dividing the ordinate of the `M`-th power.  By `index_le`, a solution
with abscissa `2k + 1`, `k ∈ T(S)`, is the `n`-th power with `n ≤ M`.

Main results:

* `smoothB_iff`: a Boolean test for `S`-smoothness.
* `pow_index_bound`: the bound `n ≤ M`.
* `table_sound`: if `tableOK P rows = true` then `k ∈ T(S) ↔ k ∈ result P rows`.
-/
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic
import Smooth139.PellReduction
import Smooth139.Stormer

namespace Smooth139

open Pell

/-! ### A Boolean smoothness test -/

/-- `m ≠ 0` and `m` divides `P ^ ⌊log₂ m⌋`. -/
def smoothB (P m : ℕ) : Bool := decide (m ≠ 0 ∧ m ∣ P ^ Nat.log2 m)

theorem smoothB_iff {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (m : ℕ) :
    smoothB (∏ q ∈ S, q) m = true ↔ m ∈ Nat.factoredNumbers S := by
  have hP0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero
  simp only [smoothB, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hdvd⟩
    rw [Nat.mem_factoredNumbers']
    intro p hp hpm
    have h1 : p ∣ ∏ q ∈ S, q := hp.dvd_of_dvd_pow (hpm.trans hdvd)
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp h1
    rw [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq]
    exact hq
  · intro hm
    have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm
    refine ⟨hm0, ?_⟩
    rw [← Nat.factorization_prime_le_iff_dvd hm0 (pow_ne_zero _ hP0)]
    intro p hp
    by_cases hpm : p ∣ m
    · have hpS : p ∈ S := mem_of_prime_dvd_factoredNumbers hm hp hpm
      have h1 : 0 < (∏ q ∈ S, q).factorization p :=
        hp.factorization_pos_of_dvd hP0 (Finset.dvd_prod_of_mem _ hpS)
      have h2 : m.factorization p ≤ Nat.log2 m := by
        rw [Nat.le_log2 hm0]
        calc 2 ^ m.factorization p ≤ p ^ m.factorization p :=
              Nat.pow_le_pow_left hp.two_le _
          _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      calc m.factorization p ≤ Nat.log2 m := h2
        _ = Nat.log2 m * 1 := (mul_one _).symm
        _ ≤ Nat.log2 m * (∏ q ∈ S, q).factorization p := Nat.mul_le_mul_left _ h1
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _

/-! ### The index bound for solutions coming from smooth pairs -/

/-- Let `a₁` be the fundamental solution of `X ^ 2 - D * Y ^ 2 = 1`, and suppose that `t` divides
the ordinate of `a₁ ^ M` and that every prime of `S` divides `D` or `t`.  If `k ∈ T(S)` has
`pellD k = D`, then `2k + 1` is the abscissa of `a₁ ^ n` for some `1 ≤ n ≤ M`. -/
theorem pow_index_bound {S : Finset ℕ} (h2 : 2 ∈ S) {D : ℕ} (a₁ : Solution₁ (D : ℤ))
    (h₁ : IsFundamental a₁) {t M : ℕ} (hM : 0 < M) (ht : (t : ℤ) ∣ (a₁ ^ M).y)
    (hS : ∀ q ∈ S, q ∣ D ∨ q ∣ t) {k : ℕ} (hk : k ∈ smoothPairs S) (hD : pellD k = D) :
    ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ (a₁ ^ n).x = 2 * (k : ℤ) + 1 := by
  subst hD
  have hpos := pos_of_mem_smoothPairs hk
  obtain ⟨h1, -, -, -, hx, -, hy⟩ := smoothPair_pell hk
  have hd : (0 : ℤ) < (pellD k : ℤ) := by exact_mod_cast (by omega : 0 < pellD k)
  have hxpos : 0 < (pellSolution k hpos).x := by rw [hx]; positivity
  obtain ⟨n, hn⟩ := h₁.eq_pow_of_nonneg hxpos hy.le
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn
      rw [hn, Solution₁.y_one] at hy
      exact absurd hy (lt_irrefl _)
    · exact h
  refine ⟨n, hn0, ?_, ?_⟩
  · refine index_le hd a₁ h₁.1 h₁.2.1 hn0 hM ht fun r hr hry => ?_
    rw [← hn] at hry
    rcases hS r (prime_dvd_y_mem h2 hk (pellSolution k hpos) hx hr hry) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr h
  · rw [← hn]
    exact hx

/-! ### The powers of a solution, on natural numbers -/

/-- The list `[(X_j, R_j), …, (X_{j+n-1}, R_{j+n-1})]` starting from `(X, R) = (X_j, R_j)`. -/
def iterSeq (u E : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | n + 1, X, R => (X, R) :: iterSeq u E n (u * X + E * R) (u * R + X)

lemma iterSeq_getElem? {u : ℕ} (hu : 1 ≤ u) :
    ∀ (n j X R : ℕ), (X : ℤ) = (powSeq (u : ℤ) j).1 → (R : ℤ) = (powSeq (u : ℤ) j).2 →
      ∀ i, i < n → ∃ X' R' : ℕ, (iterSeq u (u * u - 1) n X R)[i]? = some (X', R') ∧
        (X' : ℤ) = (powSeq (u : ℤ) (j + i)).1 ∧ (R' : ℤ) = (powSeq (u : ℤ) (j + i)).2 := by
  intro n
  induction n with
  | zero => intro j X R _ _ i hi; omega
  | succ n ih =>
    intro j X R hX hR i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact ⟨X, R, by simp [iterSeq], hX, hR⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hE : ((u * u - 1 : ℕ) : ℤ) = (u : ℤ) ^ 2 - 1 := by
        rw [Nat.cast_sub (Nat.mul_pos hu hu)]
        push_cast
        ring
      obtain ⟨X', R', h1, h2, h3⟩ := ih (j + 1) (u * X + (u * u - 1) * R) (u * R + X)
        (by simp only [powSeq]; push_cast; rw [hE, hX, hR])
        (by simp only [powSeq]; push_cast; rw [hX, hR]) i' (by omega)
      refine ⟨X', R', ?_, ?_, ?_⟩
      · simpa [iterSeq] using h1
      · rw [h2]; congr 2; omega
      · rw [h3]; congr 2; omega

/-! ### Rows and tables -/

/-- A row: `D`, the fundamental solution `(x, y)`, the bound `V` for the verification that it is
fundamental, and `t`, `M` with `t` dividing the ordinate of the `M`-th power. -/
structure PellRow where
  D : ℕ
  x : ℕ
  y : ℕ
  V : ℕ
  t : ℕ
  M : ℕ

/-- `m` lies strictly between two consecutive squares. -/
def nonSq (m : ℕ) : Bool :=
  decide (Nat.sqrt m * Nat.sqrt m < m ∧ m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1))

/-- The powers `1, …, M` of the solution of a row. -/
def rowSeq (r : PellRow) : List (ℕ × ℕ) := iterSeq r.x (r.x * r.x - 1) r.M r.x 1

/-- The verification of a row with respect to `P = ∏_{p ∈ S} p`. -/
def rowOK (P : ℕ) (r : PellRow) : Bool :=
  decide (0 < r.D ∧ 1 < r.x ∧ 0 < r.y ∧ r.x * r.x = 1 + r.D * (r.y * r.y) ∧
    r.x < 2 * r.D * ((r.V + 1) * (r.V + 1)) + 1 ∧ 0 < r.M ∧ P ∣ r.D * r.t) &&
  ((List.range r.V).all fun w => nonSq (1 + r.D * ((w + 1) * (w + 1)))) &&
  decide (r.t ∣ r.y * ((rowSeq r).getD (r.M - 1) (0, 0)).2)

/-- The candidates `⌊X_n / 2⌋`, `1 ≤ n ≤ M`, of a row. -/
def rowCands (r : PellRow) : List ℕ := (rowSeq r).map fun s => s.1 / 2

theorem row_sound {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (h2 : 2 ∈ S) (r : PellRow)
    (hr : rowOK (∏ q ∈ S, q) r = true) {k : ℕ} (hk : k ∈ smoothPairs S) (hD : pellD k = r.D) :
    k ∈ rowCands r := by
  obtain ⟨D, x, y, V, t, M⟩ := r
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    nonSq] at hr
  obtain ⟨⟨⟨hD0, hx1, hy0, hprop, hV, hM, hP⟩, hns⟩, ht⟩ := hr
  simp only at hD
  have hprop' : (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have : ((x * x : ℕ) : ℤ) = ((1 + D * (y * y) : ℕ) : ℤ) := congrArg _ hprop
    push_cast at this
    linear_combination this
  set a₁ : Solution₁ (D : ℤ) := Solution₁.mk x y hprop' with ha₁
  have hax : a₁.x = x := Solution₁.x_mk _ _ _
  have hay : a₁.y = y := Solution₁.y_mk _ _ _
  have h₁ : IsFundamental a₁ := by
    refine isFundamental_of_no_small hD0 a₁ (by rw [hax]; exact_mod_cast hx1)
      (by rw [hay]; exact_mod_cast hy0) V ?_ ?_
    · rw [hax]
      have : ((x : ℕ) : ℤ) < ((2 * D * ((V + 1) * (V + 1)) + 1 : ℕ) : ℤ) := by exact_mod_cast hV
      push_cast at this
      linarith
    · intro w hw1 hwV
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have := hns w' (by omega)
      rw [sq]
      exact not_isSquare_of_between this.1 this.2
  have hx1' : 1 ≤ x := by omega
  -- the ordinate of the `M`-th power
  obtain ⟨XM, RM, hgM, -, hRM⟩ := iterSeq_getElem? hx1' M 1 x 1 (by simp [powSeq])
    (by simp [powSeq]) (M - 1) (by omega)
  have ht' : (t : ℤ) ∣ (a₁ ^ M).y := by
    rw [(pow_x_y a₁ M).2, hax, hay]
    have e : 1 + (M - 1) = M := by omega
    rw [e] at hRM
    rw [← hRM]
    simp only [rowSeq, List.getD_eq_getElem?_getD, hgM, Option.getD_some] at ht
    exact_mod_cast ht
  have hS' : ∀ q ∈ S, q ∣ D ∨ q ∣ t := fun q hq =>
    ((hS q hq).dvd_mul).mp ((Finset.dvd_prod_of_mem _ hq).trans hP)
  obtain ⟨n, hn0, hnM, hxn⟩ := pow_index_bound h2 a₁ h₁ hM ht' hS' hk hD
  obtain ⟨Xn, Rn, hgn, hXn, -⟩ := iterSeq_getElem? hx1' M 1 x 1 (by simp [powSeq])
    (by simp [powSeq]) (n - 1) (by omega)
  have e : 1 + (n - 1) = n := by omega
  rw [e, ← hax, ← (pow_x_y a₁ n).1, hxn] at hXn
  have hXk : Xn = 2 * k + 1 := by exact_mod_cast hXn
  simp only [rowCands, rowSeq, List.mem_map]
  refine ⟨(Xn, Rn), List.mem_of_getElem? hgn, ?_⟩
  simp only [hXk]
  omega

/-- The verification of a table: every row is verified, and every divisor `D > 1` of `P` has a
row. -/
def tableOK (P : ℕ) (rows : List PellRow) : Bool :=
  rows.all (rowOK P) &&
  (List.range (P + 1)).all fun D => decide (1 < D → D ∣ P → ∃ r ∈ rows, r.D = D)

/-- The values `k` produced by a table: the candidates of all rows that pass the smoothness
test for `k` and `k + 1`. -/
def result (P : ℕ) (rows : List PellRow) : List ℕ :=
  (rows.flatMap rowCands).filter fun k => smoothB P k && smoothB P (k + 1)

/-- A verified table determines `T(S)`. -/
theorem table_sound {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (h2 : 2 ∈ S) (rows : List PellRow)
    (h : tableOK (∏ q ∈ S, q) rows = true) (k : ℕ) :
    k ∈ smoothPairs S ↔ k ∈ result (∏ q ∈ S, q) rows := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hrows, hcover⟩ := h
  simp only [result, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, smoothB_iff hS]
  constructor
  · intro hk
    refine ⟨?_, hk.1, hk.2⟩
    have hpos := pos_of_mem_smoothPairs hk
    have h1 := one_lt_sqfreePart_mul_succ hpos
    have hdvd : pellD k ∣ ∏ q ∈ S, q := by
      rw [pellD_eq_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (pellSupport_subset hk)
    have hP0 : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).pos
    obtain ⟨r, hr, hrD⟩ := hcover (pellD k) (Nat.lt_succ_of_le (Nat.le_of_dvd hP0 hdvd)) h1 hdvd
    exact ⟨r, hr, row_sound hS h2 r (hrows r hr) hk hrD.symm⟩
  · rintro ⟨-, hk, hk1⟩
    exact ⟨hk, hk1⟩

end Smooth139

#print axioms Smooth139.smoothB_iff
#print axioms Smooth139.pow_index_bound
#print axioms Smooth139.table_sound
