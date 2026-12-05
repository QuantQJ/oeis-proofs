import PellIndex.EvenIndex
import PellIndex.Compute
import PellIndex.UpperBounds

/-!
# Index 16: `a(16) = 607` from the finite check

A pair of index 16 with all prime factors below 607 gives `v = T_8(u)` with `(v, v+1) = (v, 2s²)`
a pair of consecutive integers with all prime factors below 607, and every prime factor of `v`
is one of the twelve primes `q ≤ 601` with `q ≡ ±1 (mod 32)`.  So `2v+1` is the first coordinate
of a solution of `x² − 2M y² = 1` with `M` a product of a subset of these primes, of exponent at
most 301 by `pell_smooth_index_le`.

* `Index16FiniteCheck` : the statement checked by the programs in `sequence/a16/` for the 4096
  equations: the least positive solution has a second coordinate with a prime factor `≥ 607`, or
  no exponent `1 ≤ i ≤ 310` gives a candidate `v` of the form `T_8(u)`, `u ≥ 2`.
* `index16_lower_bound`, `a_sixteen` : `a(16) = 607`, assuming `Index16FiniteCheck`.
-/

namespace PellIndex.Index16

open Pell

/-- The primes `q ≤ 601` with `q ≡ ±1 (mod 32)`. -/
def Q16 : List ℕ := [31, 97, 127, 191, 193, 223, 257, 353, 383, 449, 479, 577]

/-- The finite check of `sequence/a16/`: for each `M` dividing the product of `Q16`, with `a` the
least positive solution of `x² − 2M y² = 1`: either the second coordinate of `a` has a prime
factor `≥ 607`, or for each exponent `1 ≤ i ≤ 310`, if the first coordinate of `a^i` is `2v+1`
with `v > 1`, all prime factors of `v` in `Q16`, `v + 1` twice a square and all prime factors of
`v + 1` below 607, then `v` is not `T_8(u)` for an integer `u ≥ 2`. -/
def Index16FiniteCheck : Prop := AuxCheck Q16 607 310 8

/-- Primes below 607 dividing a value `T_8(u)` are in `Q16`. -/
theorem prime_dvd_cheb_eight (q : ℕ) (hq : q.Prime) (hlt : q < 607) (u : ℤ)
    (h : (q : ℤ) ∣ cheb 8 u) : q ∈ Q16 := by
  refine mem_of_rootCheck 607 Q16 (fun t => 128 * t ^ 8 + 160 * t ^ 4 + 1)
    (fun t => 256 * t ^ 6 + 32 * t ^ 2) (fun u => cheb 8 u)
    (fun t => by rw [cheb_eight]; push_cast; ring) (fun q u => ?_) (by decide +kernel) q hq hlt u h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  simp only [cheb_eight]
  exact ((((h1.pow 8).mul_left 128).sub ((h1.pow 6).mul_left 256)).add
    ((h1.pow 4).mul_left 160) |>.sub ((h1.pow 2).mul_left 32)).add_right 1

theorem prime_lt_607 (p : ℕ) (hp : p.Prime) (hlt : p < 607) : p ≤ 601 := by
  by_contra h
  have h1 : 601 < p := not_le.1 h
  interval_cases p <;> norm_num at hp

/-- No pair of index 16 has all prime factors below 607. -/
theorem index16_lower_bound (hcheck : Index16FiniteCheck) (k : ℕ) (hk : 1 ≤ k)
    (hidx : pellIndex k = 16) : 607 ≤ Nat.maxPrimeFac (k * (k + 1)) := by
  by_contra h
  have h1 : 1 < k * (k + 1) := by nlinarith
  have hsm := (maxPrimeFac_lt_iff h1).1 (not_le.1 h)
  exact no_pair_of_auxCheck 4 607 601 310 Q16 prime_dvd_cheb_eight prime_lt_607 (by norm_num)
    hcheck k hk hidx hsm

end PellIndex.Index16

namespace PellIndex

/-- `a(16) = 607`, assuming the finite check. -/
theorem a_sixteen (hcheck : Index16.Index16FiniteCheck) : a 16 = 607 :=
  a_eq 354079488 (by norm_num) pellIndex_354079488 maxPrimeFac_354079488
    (Index16.index16_lower_bound hcheck)

end PellIndex
