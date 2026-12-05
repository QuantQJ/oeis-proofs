/-
The complete sets `T(S)` for the primes up to 7 and for the primes up to 13, with no hypotheses.

Each set is determined by a verified table (file `PellTable`): for every `D > 1` dividing the
product of the primes, the fundamental solution of `X ^ 2 - D * Y ^ 2 = 1` and a bound for the
index of its powers obtained from Størmer's theorem (file `Stormer`).  The tables are verified by
kernel evaluation.

Main results:

* `smoothPairs_S7`, `card_S7`, `isGreatest_S7`, `seven_smooth_complete`: there are exactly 23
  positive integers `k` such that `k` and `k + 1` have no prime divisor greater than 7; the
  largest is 4374.
* `smoothPairs_S13`, `card_S13`, `isGreatest_S13`, `thirteen_smooth_complete`: there are exactly
  68 positive integers `k` such that `k` and `k + 1` have no prime divisor greater than 13; the
  largest is 123200.
-/
import Smooth139.PellTable

namespace Smooth139

/-! ### From a verified table to the set -/

/-- If the table is verified and its result has the same elements as the list `l`, then
`T(S) = {k | k ∈ l}`. -/
theorem smoothPairs_eq_of_table {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (h2 : 2 ∈ S) {P : ℕ}
    (hP : ∏ q ∈ S, q = P) (rows : List PellRow) (h : tableOK P rows = true) (l : List ℕ)
    (hl : ((result P rows).all (fun k => decide (k ∈ l)) &&
      l.all (fun k => decide (k ∈ result P rows))) = true) :
    smoothPairs S = {k | k ∈ l} := by
  subst hP
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
  ext k
  rw [table_sound hS h2 rows h k]
  exact ⟨fun hk => hl.1 k hk, fun hk => hl.2 k hk⟩

/-- `T(S)` in elementary terms when `S` is the set of primes up to `B`. -/
theorem smoothPairs_eq_setOf {S : Finset ℕ} {B : ℕ} (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≤ B) :
    smoothPairs S = {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ B) ∧
      ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ B} := by
  ext k
  constructor
  · intro hk
    refine ⟨pos_of_mem_smoothPairs hk, fun q hq hqk => ?_, fun q hq hqk => ?_⟩
    · exact ((hS q).mp (mem_of_prime_dvd_factoredNumbers hk.1 hq hqk)).2
    · exact ((hS q).mp (mem_of_prime_dvd_factoredNumbers hk.2 hq hqk)).2
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.mem_factoredNumbers'.mpr fun q hq hqk => (hS q).mpr ⟨hq, h1 q hq hqk⟩,
      Nat.mem_factoredNumbers'.mpr fun q hq hqk => (hS q).mpr ⟨hq, h2 q hq hqk⟩⟩

lemma ncard_setOf_mem_list (l : List ℕ) : {k | k ∈ l}.ncard = l.toFinset.card := by
  have : {k | k ∈ l} = (↑l.toFinset : Set ℕ) := by
    ext k
    simp
  rw [this, Set.ncard_coe_finset]

/-! ### The primes up to 7 -/

/-- The primes up to 7. -/
def S7 : Finset ℕ := {2, 3, 5, 7}

lemma mem_S7 (q : ℕ) : q ∈ S7 ↔ q.Prime ∧ q ≤ 7 := by
  have h : S7 = Nat.primesBelow 8 := by decide
  rw [h, Nat.mem_primesBelow]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by first | assumption | omega, by first | assumption | omega⟩

/-- For each `D > 1` dividing `210`: `⟨D, x, y, V, t, M⟩`. -/
def rows7 : List PellRow := [
  ⟨2, 3, 2, 0, 105, 6⟩, ⟨3, 2, 1, 0, 70, 12⟩, ⟨5, 9, 4, 0, 42, 4⟩, ⟨6, 5, 2, 0, 35, 4⟩,
  ⟨7, 8, 3, 0, 30, 6⟩, ⟨10, 19, 6, 0, 21, 4⟩, ⟨14, 15, 4, 0, 15, 2⟩, ⟨15, 4, 1, 0, 14, 6⟩,
  ⟨21, 55, 12, 1, 10, 2⟩, ⟨30, 11, 2, 0, 7, 3⟩, ⟨35, 6, 1, 0, 6, 2⟩, ⟨42, 13, 2, 0, 5, 3⟩,
  ⟨70, 251, 30, 1, 3, 1⟩, ⟨105, 41, 4, 0, 2, 1⟩, ⟨210, 29, 2, 0, 1, 1⟩]

/-- The 23 values of `k`. -/
def list7 : List ℕ := [
  1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 20, 24, 27, 35, 48, 49, 63, 80, 125, 224, 2400, 4374]

theorem tableOK_rows7 : tableOK 210 rows7 = true := by decide +kernel

/-- `T({2, 3, 5, 7})` is the list `list7`. -/
theorem smoothPairs_S7 : smoothPairs S7 = {k | k ∈ list7} :=
  smoothPairs_eq_of_table (fun q hq => ((mem_S7 q).mp hq).1) (by decide) (by decide) rows7
    tableOK_rows7 list7 (by decide +kernel)

theorem card_S7 : (smoothPairs S7).ncard = 23 := by
  rw [smoothPairs_S7, ncard_setOf_mem_list]
  decide +kernel

theorem isGreatest_S7 : IsGreatest (smoothPairs S7) 4374 := by
  rw [smoothPairs_S7]
  exact ⟨by decide, (by decide : ∀ k ∈ list7, k ≤ 4374)⟩

/-- There are exactly 23 positive integers `k` such that `k` and `k + 1` have no prime divisor
greater than 7, and the largest is 4374. -/
theorem seven_smooth_complete :
    {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 7) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 7}.ncard = 23 ∧
      IsGreatest {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 7) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 7} 4374 := by
  rw [← smoothPairs_eq_setOf mem_S7]
  exact ⟨card_S7, isGreatest_S7⟩

/-! ### The primes up to 13 -/

/-- The primes up to 13. -/
def S13 : Finset ℕ := {2, 3, 5, 7, 11, 13}

lemma mem_S13 (q : ℕ) : q ∈ S13 ↔ q.Prime ∧ q ≤ 13 := by
  have h : S13 = Nat.primesBelow 14 := by decide
  rw [h, Nat.mem_primesBelow]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by first | assumption | omega, by first | assumption | omega⟩

/-- For each `D > 1` dividing `30030`: `⟨D, x, y, V, t, M⟩`. -/
def rows13 : List PellRow := [
  ⟨2, 3, 2, 0, 15015, 42⟩, ⟨3, 2, 1, 0, 10010, 60⟩, ⟨5, 9, 4, 0, 6006, 140⟩,
  ⟨6, 5, 2, 0, 5005, 84⟩, ⟨7, 8, 3, 0, 4290, 42⟩, ⟨10, 19, 6, 0, 3003, 12⟩,
  ⟨11, 10, 3, 0, 2730, 42⟩, ⟨13, 649, 180, 4, 2310, 4⟩, ⟨14, 15, 4, 0, 2145, 30⟩,
  ⟨15, 4, 1, 0, 2002, 210⟩, ⟨21, 55, 12, 1, 1430, 14⟩, ⟨22, 197, 42, 2, 1365, 6⟩,
  ⟨26, 51, 10, 0, 1155, 20⟩, ⟨30, 11, 2, 0, 1001, 6⟩, ⟨33, 23, 4, 0, 910, 84⟩,
  ⟨35, 6, 1, 0, 858, 6⟩, ⟨39, 25, 4, 0, 770, 6⟩, ⟨42, 13, 2, 0, 715, 30⟩, ⟨55, 89, 12, 0, 546, 12⟩,
  ⟨65, 129, 16, 0, 462, 6⟩, ⟨66, 65, 8, 0, 455, 4⟩, ⟨70, 251, 30, 1, 429, 35⟩,
  ⟨77, 351, 40, 1, 390, 2⟩, ⟨78, 53, 6, 0, 385, 15⟩, ⟨91, 1574, 165, 2, 330, 2⟩,
  ⟨105, 41, 4, 0, 286, 6⟩, ⟨110, 21, 2, 0, 273, 14⟩, ⟨130, 6499, 570, 4, 231, 15⟩,
  ⟨143, 12, 1, 0, 210, 12⟩, ⟨154, 21295, 1716, 8, 195, 2⟩, ⟨165, 1079, 84, 1, 182, 2⟩,
  ⟨182, 27, 2, 0, 165, 6⟩, ⟨195, 14, 1, 0, 154, 6⟩, ⟨210, 29, 2, 0, 143, 35⟩,
  ⟨231, 76, 5, 0, 130, 6⟩, ⟨273, 727, 44, 1, 110, 3⟩, ⟨286, 561835, 33222, 31, 105, 2⟩,
  ⟨330, 109, 6, 0, 91, 21⟩, ⟨385, 95831, 4884, 11, 78, 7⟩, ⟨390, 79, 4, 0, 77, 20⟩,
  ⟨429, 1524095, 73584, 42, 70, 2⟩, ⟨455, 64, 3, 0, 66, 10⟩, ⟨462, 43, 2, 0, 65, 21⟩,
  ⟨546, 701, 30, 0, 55, 6⟩, ⟨715, 75646, 2829, 7, 42, 6⟩, ⟨770, 111, 4, 0, 39, 6⟩,
  ⟨858, 703, 24, 0, 35, 3⟩, ⟨910, 181, 6, 0, 33, 3⟩, ⟨1001, 1060905, 33532, 23, 30, 2⟩,
  ⟨1155, 34, 1, 0, 26, 14⟩, ⟨1365, 25271, 684, 3, 22, 5⟩, ⟨1430, 13311, 352, 2, 21, 6⟩,
  ⟨2002, 11325887, 253128, 53, 15, 3⟩, ⟨2145, 28159, 608, 2, 14, 4⟩, ⟨2310, 769, 16, 0, 13, 6⟩,
  ⟨2730, 209, 4, 0, 11, 2⟩, ⟨3003, 274, 5, 0, 10, 2⟩, ⟨4290, 131, 2, 0, 7, 4⟩,
  ⟨5005, 44268809311, 625742712, 2102, 6, 1⟩, ⟨6006, 155, 2, 0, 5, 2⟩, ⟨10010, 2001, 20, 0, 3, 2⟩,
  ⟨15015, 3431, 28, 0, 2, 1⟩, ⟨30030, 4159, 24, 0, 1, 1⟩]

/-- The 68 values of `k`. -/
def list13 : List ℕ := [
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 24, 25, 26, 27, 32, 35, 39, 44, 48,
  49, 54, 55, 63, 64, 65, 77, 80, 90, 98, 99, 104, 120, 125, 143, 168, 175, 195, 224, 242, 324,
  350, 351, 363, 384, 440, 539, 624, 675, 728, 1000, 1715, 2079, 2400, 3024, 4095, 4224, 4374,
  6655, 9800, 10647, 123200]

set_option maxRecDepth 100000 in
theorem tableOK_rows13 : tableOK 30030 rows13 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `T({2, 3, 5, 7, 11, 13})` is the list `list13`. -/
theorem smoothPairs_S13 : smoothPairs S13 = {k | k ∈ list13} :=
  smoothPairs_eq_of_table (fun q hq => ((mem_S13 q).mp hq).1) (by decide) (by decide) rows13
    tableOK_rows13 list13 (by decide +kernel)

theorem card_S13 : (smoothPairs S13).ncard = 68 := by
  rw [smoothPairs_S13, ncard_setOf_mem_list]
  decide +kernel

theorem isGreatest_S13 : IsGreatest (smoothPairs S13) 123200 := by
  rw [smoothPairs_S13]
  exact ⟨by decide, (by decide : ∀ k ∈ list13, k ≤ 123200)⟩

/-- There are exactly 68 positive integers `k` such that `k` and `k + 1` have no prime divisor
greater than 13, and the largest is 123200. -/
theorem thirteen_smooth_complete :
    {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 13) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 13}.ncard = 68 ∧
      IsGreatest {k : ℕ | 0 < k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ 13) ∧
        ∀ q : ℕ, q.Prime → q ∣ k + 1 → q ≤ 13} 123200 := by
  rw [← smoothPairs_eq_setOf mem_S13]
  exact ⟨card_S13, isGreatest_S13⟩

end Smooth139

#print axioms Smooth139.smoothPairs_S7
#print axioms Smooth139.seven_smooth_complete
#print axioms Smooth139.smoothPairs_S13
#print axioms Smooth139.thirteen_smooth_complete
