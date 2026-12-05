import PellIndex.EvenIndex
import PellIndex.Compute
import PellIndex.UpperBounds

/-!
# Index 12: `a(12) = 167` from the finite check

A pair of index 12 with all prime factors below 167 gives `v = T_6(u)` with `(v, v+1) = (v, 2s²)`
a pair of consecutive integers with all prime factors below 167, and every prime factor of `v`
is one of the sixteen primes `q ≤ 163` with `q ≡ ±1 (mod 8)`.  So `2v+1` is the first coordinate
of a solution of `x² − 2M y² = 1` with `M` a product of a subset of these primes, of exponent at
most 82 by `pell_smooth_index_le`.

* `Index12FiniteCheck` : the statement checked by the programs in `sequence/a12/` for the 65536
  equations: the least positive solution has a second coordinate with a prime factor `≥ 167`, or
  no exponent `1 ≤ i ≤ 164` gives a candidate `v` of the form `T_6(u)`, `u ≥ 2`.
* `index12_lower_bound`, `a_twelve` : `a(12) = 167`, assuming `Index12FiniteCheck`.
-/

namespace PellIndex.Index12

open Pell

/-- The primes `q ≤ 163` with `q ≡ ±1 (mod 8)`. -/
def Q12 : List ℕ := [7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 103, 113, 127, 137, 151]

/-- The finite check of `sequence/a12/`: for each `M` dividing the product of `Q12`, with `a` the
least positive solution of `x² − 2M y² = 1`: either the second coordinate of `a` has a prime
factor `≥ 167`, or for each exponent `1 ≤ i ≤ 164`, if the first coordinate of `a^i` is `2v+1`
with `v > 1`, all prime factors of `v` in `Q12`, `v + 1` twice a square and all prime factors of
`v + 1` below 167, then `v` is not `T_6(u)` for an integer `u ≥ 2`. -/
def Index12FiniteCheck : Prop := AuxCheck Q12 167 164 6

/-- Primes below 167 dividing a value `T_6(u)` are in `Q12`. -/
theorem prime_dvd_cheb_six (q : ℕ) (hq : q.Prime) (hlt : q < 167) (u : ℤ)
    (h : (q : ℤ) ∣ cheb 6 u) : q ∈ Q12 := by
  refine mem_of_rootCheck 167 Q12 (fun t => 32 * t ^ 6 + 18 * t ^ 2)
    (fun t => 48 * t ^ 4 + 1) (fun u => cheb 6 u)
    (fun t => by rw [cheb_six]; push_cast; ring) (fun q u => ?_) (by decide +kernel) q hq hlt u h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  simp only [cheb_six]
  exact ((((h1.pow 6).mul_left 32).sub ((h1.pow 4).mul_left 48)).add
    ((h1.pow 2).mul_left 18)).sub_right 1

theorem prime_lt_167 (p : ℕ) (hp : p.Prime) (hlt : p < 167) : p ≤ 163 := by
  by_contra h
  have h1 : 163 < p := not_le.1 h
  interval_cases p <;> norm_num at hp

/-- No pair of index 12 has all prime factors below 167. -/
theorem index12_lower_bound (hcheck : Index12FiniteCheck) (k : ℕ) (hk : 1 ≤ k)
    (hidx : pellIndex k = 12) : 167 ≤ Nat.maxPrimeFac (k * (k + 1)) := by
  by_contra h
  have h1 : 1 < k * (k + 1) := by nlinarith
  have hsm := (maxPrimeFac_lt_iff h1).1 (not_le.1 h)
  exact no_pair_of_auxCheck 3 167 163 164 Q12 prime_dvd_cheb_six prime_lt_167 (by norm_num)
    hcheck k hk hidx hsm

end PellIndex.Index12

namespace PellIndex

/-- `a(12) = 167`, assuming the finite check. -/
theorem a_twelve (hcheck : Index12.Index12FiniteCheck) : a 12 = 167 :=
  a_eq 14177903040 (by norm_num) pellIndex_14177903040 maxPrimeFac_14177903040
    (Index12.index12_lower_bound hcheck)

end PellIndex
