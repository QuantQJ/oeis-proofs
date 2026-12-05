import PellIndex.EvenIndex
import PellIndex.Compute
import PellIndex.UpperBounds

/-!
# Index 9: `a(9) = 181` from the finite check

Let `k` have index 9 with all prime factors of `k(k+1)` below 181, `2k+1 = T_9(u)` with `u` the
first coordinate of the fundamental solution.  Then `u` is odd, and with `v = T_3(u)`, `Z = 2v`
the identity `T_9(u)² − 1 = (v² − 1)(4v² − 1)²` shows that every prime factor of `Z² − 1` lies in

`S = {3, 17, 19, 37, 53, 71, 73, 89, 107, 109, 127, 163, 179}`.

Writing `Z² − 1 = D y²` with `D` squarefree: `D ∣ ∏ S`, `D ≡ 3 (mod 8)`, `D ≡ 3, 8 (mod 9)`, and
`(Z, y)` is a solution of `x² − D y² = 1` of exponent at most 90 by `pell_smooth_index_le`.

* `Index9FiniteCheck` : the statement checked by the programs in `sequence/a9/` for these
  discriminants: the least positive solution has a second coordinate with a prime factor outside
  `S`, or the only odd `t ≥ 3` with `2 T_3(t)` the first coordinate of a solution of exponent
  `1 ≤ n ≤ 180` and all prime factors of `T_9(t)² − 1` at most 179 is `t = 7`.
* `index9_lower_bound`, `a_nine` : `a(9) = 181`, assuming `Index9FiniteCheck`.  The base `t = 7`
  is excluded because `7 = T_2(2)`, so `T_9(7) = T_18(2)` has index divisible by 18.
-/

namespace PellIndex.Index9

open Pell

/-- The primes `p ≤ 179` dividing a value `4 T_3(u)² − 1`. -/
def S9 : List ℕ := [3, 17, 19, 37, 53, 71, 73, 89, 107, 109, 127, 163, 179]

/-- The finite check of `sequence/a9/`: for each `D` dividing the product of `S9` with
`D ≡ 3 (mod 8)` and `D ≡ 3` or `8 (mod 9)`, with `a` the least positive solution of
`x² − D y² = 1`: either the second coordinate of `a` has a prime factor outside `S9`, or for each
exponent `1 ≤ n ≤ 180` and each odd `t ≥ 3`, if the first coordinate of `a^n` is `2 T_3(t)` and
every prime factor of `T_9(t)² − 1` is at most 179, then `t = 7`. -/
def Index9FiniteCheck : Prop :=
  ∀ D : ℕ, D ∣ S9.prod → D % 8 = 3 → (D % 9 = 3 ∨ D % 9 = 8) →
    ∀ a : Solution₁ (D : ℤ), IsFundamental a →
      (∃ p : ℕ, p.Prime ∧ p ∉ S9 ∧ (p : ℤ) ∣ a.y) ∨
      ∀ n ∈ Finset.Icc 1 180, ∀ t : ℤ, 3 ≤ t → Odd t → (a ^ n).x = 2 * cheb 3 t →
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ cheb 9 t ^ 2 - 1 → p ≤ 179) → t = 7

/-- Primes below 181 dividing a value `4 T_3(u)² − 1` are in `S9`. -/
theorem prime_dvd_aux (q : ℕ) (hq : q.Prime) (hlt : q < 181) (u : ℤ)
    (h : (q : ℤ) ∣ 4 * cheb 3 u ^ 2 - 1) : q ∈ S9 := by
  refine mem_of_rootCheck 181 S9 (fun t => 64 * t ^ 6 + 36 * t ^ 2) (fun t => 96 * t ^ 4 + 1)
    (fun u => 4 * cheb 3 u ^ 2 - 1) (fun t => by rw [cheb_three]; push_cast; ring) (fun q u => ?_)
    (by decide +kernel) q hq hlt u h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  simp only [cheb_three]
  exact (((((h1.pow 3).mul_left 4).sub (h1.mul_left 3)).pow 2).mul_left 4).sub_right 1

theorem prime_lt_181 (p : ℕ) (hp : p.Prime) (hlt : p < 181) : p ≤ 179 := by
  by_contra h
  have h1 : 179 < p := not_le.1 h
  interval_cases p
  norm_num at hp

/-- A positive integer all of whose prime factors are `±1 (mod 9)` is `±1 (mod 9)`. -/
theorem mod_nine_of_primes (y : ℕ) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ y → p % 9 = 1 ∨ p % 9 = 8) : y % 9 = 1 ∨ y % 9 = 8 := by
  induction y using Nat.recOnMul with
  | zero => exact absurd rfl hy
  | one => left; rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha := iha (left_ne_zero_of_mul hy) fun p hp hpa => h p hp (hpa.mul_right b)
    have hb := ihb (right_ne_zero_of_mul hy) fun p hp hpb => h p hp (hpb.mul_left a)
    rw [Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

theorem prime_dvd_four_mul {p k : ℕ} (hp : p.Prime) (h : p ∣ 4 * k * (k + 1)) :
    p = 2 ∨ p ∣ k * (k + 1) := by
  rw [mul_assoc] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
  · exact Or.inr h

/-- No pair of index 9 has all prime factors below 181. -/
theorem index9_lower_bound (hcheck : Index9FiniteCheck) (k : ℕ) (hk : 1 ≤ k)
    (hidx : pellIndex k = 9) : 181 ≤ Nat.maxPrimeFac (k * (k + 1)) := by
  by_contra hlt
  have hk1 : 1 < k * (k + 1) := by nlinarith
  have hsm := (maxPrimeFac_lt_iff hk1).1 (not_le.1 hlt)
  obtain ⟨-, D0, a0, -, ha0, hx⟩ := exists_fundamental_of_pellIndex hk hidx
  have hu2 : 2 ≤ a0.x := ha0.1
  -- the base is odd
  have hodd : Odd a0.x := by
    rcases Int.even_or_odd a0.x with ⟨c, hc⟩ | h
    · exfalso
      rw [cheb_nine, cheb_three, hc] at hx
      have : (2 : ℤ) ∣ 2 * k + 1 := by
        rw [← hx]
        exact ⟨16 * (16 * c ^ 3 - 3 * c) ^ 3 - 3 * (16 * c ^ 3 - 3 * c), by ring⟩
      omega
    · exact h
  obtain ⟨c, hc⟩ := id hodd
  have hv1 : 1 < cheb 3 a0.x := by
    rw [← pow_x_eq_cheb]; exact one_lt_pow_x a0 ha0 (by norm_num)
  have hv : cheb 3 a0.x = 2 * (2 * a0.x ^ 3 - 2 * a0.x + c) + 1 := by
    rw [cheb_three]; linear_combination hc
  -- `N = Z² − 1`
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by nlinarith : (0 : ℤ) ≤ 4 * cheb 3 a0.x ^ 2 - 1)
  have hN8 : N % 8 = 3 := by
    have h8 : (N : ℤ) = 8 * (2 * (2 * a0.x ^ 3 - 2 * a0.x + c) ^ 2 +
        2 * (2 * a0.x ^ 3 - 2 * a0.x + c)) + 3 := by
      rw [← hN, hv]; ring
    generalize 2 * (2 * a0.x ^ 3 - 2 * a0.x + c) ^ 2 + 2 * (2 * a0.x ^ 3 - 2 * a0.x + c) = W at h8
    omega
  have hN9 : N % 9 = 3 ∨ N % 9 = 8 := by
    have h1 : a0.x ≡ a0.x % 9 [ZMOD 9] := (Int.mod_modEq _ 9).symm
    have h2 : 4 * cheb 3 a0.x ^ 2 - 1 ≡
        4 * (4 * (a0.x % 9) ^ 3 - 3 * (a0.x % 9)) ^ 2 - 1 [ZMOD 9] := by
      rw [cheb_three]
      exact (((((h1.pow 3).mul_left 4).sub (h1.mul_left 3)).pow 2).mul_left 4).sub_right 1
    rw [hN] at h2
    have hr0 := Int.emod_nonneg a0.x (by norm_num : (9 : ℤ) ≠ 0)
    have hr9 := Int.emod_lt_of_pos a0.x (by norm_num : (0 : ℤ) < 9)
    generalize a0.x % 9 = r at h2 hr0 hr9
    unfold Int.ModEq at h2
    interval_cases r <;> norm_num at h2 <;> omega
  have hN0 : N ≠ 0 := by omega
  -- prime factors of `N`
  have hNp : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S9 ∧ p < 181 := by
    intro p hp hpN
    have hpZ : (p : ℤ) ∣ 4 * cheb 3 a0.x ^ 2 - 1 := by rw [hN]; exact_mod_cast hpN
    have h4 : (p : ℤ) ∣ ((4 * k * (k + 1) : ℕ) : ℤ) := by
      have e : ((4 * k * (k + 1) : ℕ) : ℤ) =
          (cheb 3 a0.x ^ 2 - 1) * (4 * cheb 3 a0.x ^ 2 - 1) ^ 2 := by
        rw [← cheb_nine_sq_sub_one, hx]; push_cast; ring
      rw [e]; exact Dvd.dvd.mul_left (dvd_pow hpZ two_ne_zero) _
    have h4' : p ∣ 4 * k * (k + 1) := by exact_mod_cast h4
    rcases prime_dvd_four_mul hp h4' with rfl | h
    · omega
    · exact ⟨prime_dvd_aux p hp (hsm p hp h) _ hpZ, hsm p hp h⟩
  -- the squarefree part
  obtain ⟨hDsq, y, hy⟩ := (sqfreePart_eq_iff (d := sqfreePart N) hN0).1 rfl
  generalize sqfreePart N = D at hDsq hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    exact hN0 hy
  have hDS : D ∣ S9.prod := dvd_prod_of_squarefree hDsq fun p hp hpD =>
    (hNp p hp (hpD.trans ⟨y ^ 2, hy⟩)).1
  have hyp : ∀ p : ℕ, p.Prime → p ∣ y → p ∈ S9 ∧ p < 181 := fun p hp hpy =>
    hNp p hp (by rw [hy]; exact Dvd.dvd.mul_left (dvd_pow hpy two_ne_zero) _)
  have hD8 : D % 8 = 3 := by
    have key : ∀ s < 8, ∀ r < 8, (s * r ^ 2) % 8 = 3 → s = 3 := by decide
    refine key (D % 8) (Nat.mod_lt _ (by norm_num)) (y % 8) (Nat.mod_lt _ (by norm_num)) ?_
    rw [← hN8, hy]
    exact (Nat.mod_modEq D 8).mul ((Nat.mod_modEq y 8).pow 2)
  have hy9 : y % 9 = 1 ∨ y % 9 = 8 := by
    refine mod_nine_of_primes y hy0 fun p hp hpy => ?_
    have h9S : ∀ p ∈ S9, p ≠ 3 → p % 9 = 1 ∨ p % 9 = 8 := by decide
    refine h9S p (hyp p hp hpy).1 ?_
    rintro rfl
    obtain ⟨z, rfl⟩ := hpy
    have h9 : N = 9 * (D * z ^ 2) := by rw [hy]; ring
    generalize D * z ^ 2 = w at h9
    omega
  have hD9 : D % 9 = 3 ∨ D % 9 = 8 := by
    have key : ∀ s < 9, ∀ r < 9, (r = 1 ∨ r = 8) →
        ((s * r ^ 2) % 9 = 3 ∨ (s * r ^ 2) % 9 = 8) → s = 3 ∨ s = 8 := by decide
    refine key (D % 9) (Nat.mod_lt _ (by norm_num)) (y % 9) (Nat.mod_lt _ (by norm_num)) hy9 ?_
    have e : (D % 9 * (y % 9) ^ 2) % 9 = N % 9 := by
      rw [hy]; exact (Nat.mod_modEq D 9).mul ((Nat.mod_modEq y 9).pow 2)
    rw [e]; exact hN9
  -- the solution `(Z, y)`
  have hprop : (2 * cheb 3 a0.x) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have : ((N : ℕ) : ℤ) = (D : ℤ) * (y : ℤ) ^ 2 := by exact_mod_cast hy
    linear_combination hN + this
  obtain ⟨b, hb⟩ : ∃ b : Solution₁ (D : ℤ), b = Solution₁.mk (2 * cheb 3 a0.x) y hprop := ⟨_, rfl⟩
  have hbx : b.x = 2 * cheb 3 a0.x := by rw [hb]; exact Solution₁.x_mk _ _ _
  have hby : b.y = y := by rw [hb]; exact Solution₁.y_mk _ _ _
  have hbx1 : 1 < b.x := by rw [hbx]; linarith
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare (Solution₁.d_pos_of_one_lt_x hbx1)
    (Solution₁.d_nonsquare_of_one_lt_x hbx1)
  have hbx0 : 0 < b.x := by omega
  have hby0 : 0 ≤ b.y := by rw [hby]; exact_mod_cast Nat.zero_le y
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg hbx0 hby0
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    rw [hn] at hbx1
    simp at hbx1
  have hnle : n ≤ max 3 ((179 + 1) / 2) := by
    refine pell_smooth_index_le a ha.1 ha.2.1 n 179 fun p hp hpy => ?_
    rw [← hn, hby] at hpy
    exact prime_lt_181 p hp (hyp p hp (by exact_mod_cast hpy)).2
  have hn90 : n ≤ 90 := by
    have : max 3 ((179 + 1) / 2) = 90 := by norm_num
    omega
  have hsmooth : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ cheb 9 a0.x ^ 2 - 1 → p ≤ 179 := by
    intro p hp hpd
    rw [hx] at hpd
    have e : (2 * (k : ℤ) + 1) ^ 2 - 1 = ((4 * k * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hpd
    rcases prime_dvd_four_mul hp (by exact_mod_cast hpd) with rfl | h
    · norm_num
    · exact prime_lt_181 p hp (hsm p hp h)
  rcases hcheck D hDS hD8 hD9 a ha with ⟨p, hp, hpS, hpa⟩ | hsmall
  · have h1 : (p : ℤ) ∣ b.y := by
      rw [hn]
      exact hpa.trans (by simpa using y_dvd_y_of_dvd a (one_dvd n))
    rw [hby] at h1
    exact hpS (hyp p hp (by exact_mod_cast h1)).1
  · have h7 := hsmall n (Finset.mem_Icc.2 ⟨by omega, by omega⟩) a0.x (by omega) hodd
      (by rw [← hn, hbx]) hsmooth
    rw [h7] at hx
    have h18 : cheb 18 2 = 2 * k + 1 := by
      rw [← hx, show (18 : ℕ) = 9 * 2 from rfl, ← cheb_comp, cheb_two]; norm_num
    have := dvd_pellIndex_of_cheb hk (by norm_num) 2 (by norm_num) h18
    rw [hidx] at this
    omega

end PellIndex.Index9

namespace PellIndex

/-- `a(9) = 181`, assuming the finite check. -/
theorem a_nine (hcheck : Index9.Index9FiniteCheck) : a 9 = 181 :=
  a_eq 229568340458699 (by norm_num) pellIndex_229568340458699 maxPrimeFac_229568340458699
    (Index9.index9_lower_bound hcheck)

end PellIndex
