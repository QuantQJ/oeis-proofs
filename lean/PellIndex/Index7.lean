import PellIndex.Index9
import Mathlib.RingTheory.AdjoinRoot

/-!
# Index 7: `a(7) = 239` from the cubic-field descent, the finite check and the curve

Let `k` have index 7 with all prime factors of `k(k+1)` below 239, `2k+1 = T_7(u)` with `u` the
first coordinate of the fundamental solution.  Then `u` is odd, `z = 2u ≥ 6`, `z ≡ 2 (mod 4)`,
and by `T_7(u)² − 1 = (u² − 1) F(z)² G(z)²` the positive, odd, coprime integers `F(z)`, `G(z)`
have all prime factors in

`S = {7, 13, 29, 41, 43, 71, 83, 97, 113, 127, 139, 167, 181, 197, 211, 223}`.

Their squarefree parts `a`, `b` are coprime with `a ≡ 7`, `b ≡ 1 (mod 8)`.  All of this is proved
here.  The remaining steps use three named statements.

* `CubicFieldData` : in `ℤ[θ]`, `G(θ) = 0`: for `z ≥ 2`, `z + θ = δ w²` and `z − θ = δ' w'²`, where
  `δ` (resp. `δ'`) is a product of one generator from `genTable` for each prime dividing the
  squarefree part of `F(z)` (resp. `G(z)`).
* `Index7FiniteCheck` : the enumeration of `descent.cpp` / `replay.py`: the only selections of
  generators passing the tests modulo 8 and at the roots of `G` modulo each `q ∈ S` have
  squarefree parts `(7, 1)`.
* `RankZeroCurve` : the affine rational points of `Y² = X³ + 7X² − 98X − 343` are `(14, ±49)`.

`index7_lower_bound`, `a_seven` : `a(7) = 239` from these three statements.  From
`CubicFieldData` the local conditions are derived by the ring homomorphisms `θ ↦ r`; the finite
check gives `F(z) = 7y²`; the point `(7z, 49y)` on the curve gives `z = 2`, contradicting `z ≥ 6`.
-/

namespace PellIndex.Index7

open Pell Polynomial

/-- The primes below 239 modulo which `G` has a root. -/
def S7 : List ℕ := [7, 13, 29, 41, 43, 71, 83, 97, 113, 127, 139, 167, 181, 197, 211, 223]

/-- The polynomial `x³ − x² − 2x + 1`. -/
noncomputable def Gpoly : ℤ[X] := X ^ 3 - X ^ 2 - 2 * X + 1

/-- The ring `ℤ[θ]`, `θ³ − θ² − 2θ + 1 = 0`. -/
abbrev R : Type := AdjoinRoot Gpoly

/-- The root `θ` of `G` in `ℤ[θ]`. -/
noncomputable def θ : R := AdjoinRoot.root Gpoly

/-- The generators of `generators.txt`: `(p, c₀, c₁, c₂)` stands for the element
`c₀ + c₁ θ + c₂ θ²` of norm `p`. -/
def genTable : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 1, -1, 1), (13, 1, 0, 1), (13, 1, -2, 2), (13, 2, -2, 1), (29, 5, 0, -1), (29, 2, -3, 2),
   (29, 2, -1, 1), (41, 2, 0, 1), (41, 1, -2, 3), (41, 3, -4, 2), (43, 1, 0, 2), (43, 3, -2, 1),
   (43, 2, -4, 3), (71, 6, 0, -1), (71, 3, -5, 3), (71, 3, -1, 1), (83, 2, -1, 2),
   (83, 2, -3, 3), (83, 3, -3, 2), (97, 4, -2, 1), (97, 3, -6, 4), (97, 1, 0, 3), (113, 1, 1, 3),
   (113, 5, -3, 1), (113, 3, -7, 5), (127, 3, -4, 3), (127, 2, -2, 3), (127, 3, -2, 2),
   (139, 7, 0, -1), (139, 5, 1, 0), (139, 4, -1, 1), (167, 3, -1, 2), (167, 2, -3, 4),
   (167, 4, -5, 3), (181, 1, 0, 4), (181, 5, -2, 1), (181, 4, -8, 5), (197, 3, 0, 2),
   (197, 5, -6, 3), (197, 2, -4, 5), (211, 6, -3, 1), (211, 4, -9, 6), (211, 1, 1, 4),
   (223, 3, -7, 6), (223, 2, 1, 3), (223, 6, -5, 2)]

/-- The value `c₀ + c₁ t + c₂ t²` of a table entry at an element `t` of a commutative ring. -/
def gen {A : Type*} [CommRing A] (t : A) (c : ℕ × ℤ × ℤ × ℤ) : A :=
  (c.2.1 : A) + (c.2.2.1 : A) * t + (c.2.2.2 : A) * t ^ 2

/-- A selection: table entries over pairwise distinct primes. -/
def IsSel (sel : List (ℕ × ℤ × ℤ × ℤ)) : Prop :=
  (∀ e ∈ sel, e ∈ genTable) ∧ (sel.map Prod.fst).Nodup

/-- The product of the primes of a selection. -/
def pr (sel : List (ℕ × ℤ × ℤ × ℤ)) : ℕ := (sel.map Prod.fst).prod

/-- The product of the generators of a selection, evaluated at `t`. -/
def delta {A : Type*} [CommRing A] (t : A) (sel : List (ℕ × ℤ × ℤ × ℤ)) : A :=
  (sel.map (gen t)).prod

/-- The cubic-field input: for an integer `z ≥ 2`, if the squarefree part of `F(z)` (the norm of
`z + θ`) has all prime factors in `S7`, then `z + θ = δ w²` in `ℤ[θ]` with `δ` the product of one
table generator over each prime dividing that squarefree part; likewise for `G(z)` and `z − θ`. -/
def CubicFieldData : Prop :=
  ∀ z : ℤ, 2 ≤ z →
    ((∀ p : ℕ, p.Prime → p ∣ sqfreePart (F z).natAbs → p ∈ S7) →
      ∃ (sel : List (ℕ × ℤ × ℤ × ℤ)) (w : R), IsSel sel ∧ pr sel = sqfreePart (F z).natAbs ∧
        (z : R) + θ = delta θ sel * w ^ 2) ∧
    ((∀ p : ℕ, p.Prime → p ∣ sqfreePart (G z).natAbs → p ∈ S7) →
      ∃ (sel : List (ℕ × ℤ × ℤ × ℤ)) (w : R), IsSel sel ∧ pr sel = sqfreePart (G z).natAbs ∧
        (z : R) - θ = delta θ sel * w ^ 2)

/-- The finite check of `descent.cpp` and `replay.py`: let `selF`, `selG` be selections over
coprime products of primes that are `7` and `1` modulo 8.  Suppose that for `z₈ = 2` or `6` both
`z₈ + θ ≡ δ_F w²` and `z₈ − θ ≡ δ_G w²` are solvable modulo `8` in `ℤ[θ]`, and that for every
`q ∈ S7` there is a residue `z_q` such that at every root `r` of `G` modulo `q` both
`z_q + r = δ_F(r) t²` and `z_q − r = δ_G(r) t²` are solvable.  Then the products of primes are
`7` and `1`. -/
def Index7FiniteCheck : Prop :=
  ∀ selF selG : List (ℕ × ℤ × ℤ × ℤ), IsSel selF → IsSel selG →
    Nat.Coprime (pr selF) (pr selG) → pr selF % 8 = 7 → pr selG % 8 = 1 →
    (∃ z8 : ℤ, (z8 = 2 ∨ z8 = 6) ∧
      (∃ w e : R, (z8 : R) + θ = delta θ selF * w ^ 2 + 8 * e) ∧
      (∃ w e : R, (z8 : R) - θ = delta θ selG * w ^ 2 + 8 * e)) →
    (∀ q ∈ S7, ∃ zq : ZMod q, ∀ r : ZMod q, r ^ 3 - r ^ 2 - 2 * r + 1 = 0 →
      (∃ t : ZMod q, zq + r = delta r selF * t ^ 2) ∧
      (∃ t : ZMod q, zq - r = delta r selG * t ^ 2)) →
    pr selF = 7 ∧ pr selG = 1

/-- The elliptic-curve input: the affine rational points of `Y² = X³ + 7X² − 98X − 343` are
`(14, ±49)`. -/
def RankZeroCurve : Prop :=
  ∀ X Y : ℚ, Y ^ 2 = X ^ 3 + 7 * X ^ 2 - 98 * X - 343 → X = 14 ∧ (Y = 49 ∨ Y = -49)

/-! ### Evaluation homomorphisms -/

/-- The ring homomorphism `ℤ[θ] → A`, `θ ↦ t`, for a root `t` of `G` in `A`. -/
noncomputable def evalHom {A : Type*} [CommRing A] (t : A)
    (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0) : R →+* A :=
  AdjoinRoot.lift (Int.castRingHom A) t (by simp [Gpoly, eval₂_sub, eval₂_add, eval₂_mul]; exact ht)

theorem evalHom_θ {A : Type*} [CommRing A] (t : A) (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0) :
    evalHom t ht θ = t :=
  AdjoinRoot.lift_root _

theorem evalHom_gen {A : Type*} [CommRing A] (t : A) (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0)
    (c : ℕ × ℤ × ℤ × ℤ) : evalHom t ht (gen θ c) = gen t c := by
  simp [gen, evalHom_θ]

theorem evalHom_delta {A : Type*} [CommRing A] (t : A) (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0)
    (sel : List (ℕ × ℤ × ℤ × ℤ)) : evalHom t ht (delta θ sel) = delta t sel := by
  simp only [delta, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => evalHom_gen t ht c

/-! ### The elementary reduction -/

/-- Primes below 239 dividing a value `F(z)` are in `S7`. -/
theorem prime_dvd_F (q : ℕ) (hq : q.Prime) (hlt : q < 239) (z : ℤ) (h : (q : ℤ) ∣ F z) :
    q ∈ S7 := by
  refine mem_of_rootCheck 239 S7 (fun t => t ^ 3 + t ^ 2) (fun t => 2 * t + 1) F
    (fun t => by unfold F; push_cast; ring) (fun q u => ?_) (by decide +kernel) q hq hlt z h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  unfold F
  exact (((h1.pow 3).add (h1.pow 2)).sub (h1.mul_left 2)).sub_right 1

/-- Primes below 239 dividing a value `G(z)` are in `S7`. -/
theorem prime_dvd_G (q : ℕ) (hq : q.Prime) (hlt : q < 239) (z : ℤ) (h : (q : ℤ) ∣ G z) :
    q ∈ S7 := by
  refine mem_of_rootCheck 239 S7 (fun t => t ^ 3 + 1) (fun t => t ^ 2 + 2 * t) G
    (fun t => by unfold G; push_cast; ring) (fun q u => ?_) (by decide +kernel) q hq hlt z h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  unfold G
  exact (((h1.pow 3).sub (h1.pow 2)).sub (h1.mul_left 2)).add_right 1

theorem sqfree_mod_eight (N a y r : ℕ) (hy : N = a * y ^ 2) (hN : N % 8 = r)
    (key : ∀ s < 8, ∀ t < 8, (s * t ^ 2) % 8 = r → s = r) : a % 8 = r := by
  subst hy
  refine key (a % 8) (Nat.mod_lt _ (by norm_num)) (y % 8) (Nat.mod_lt _ (by norm_num)) ?_
  rw [← hN]
  exact (Nat.mod_modEq a 8).mul ((Nat.mod_modEq y 8).pow 2)

/-- No pair of index 7 has all prime factors below 239. -/
theorem index7_lower_bound (hK : CubicFieldData) (hcheck : Index7FiniteCheck)
    (hE : RankZeroCurve) (k : ℕ) (hk : 1 ≤ k) (hidx : pellIndex k = 7) :
    239 ≤ Nat.maxPrimeFac (k * (k + 1)) := by
  by_contra hlt
  have hk1 : 1 < k * (k + 1) := by nlinarith
  have hsm := (maxPrimeFac_lt_iff hk1).1 (not_le.1 hlt)
  obtain ⟨-, D0, a0, -, ha0, hx⟩ := exists_fundamental_of_pellIndex hk hidx
  have hu2 : 2 ≤ a0.x := ha0.1
  -- the base is odd
  have hodd : Odd a0.x := by
    rcases Int.even_or_odd a0.x with ⟨c, hc⟩ | h
    · exfalso
      rw [cheb_seven, hc] at hx
      have : (2 : ℤ) ∣ 2 * k + 1 := by
        rw [← hx]
        exact ⟨c * (64 * (c + c) ^ 6 - 112 * (c + c) ^ 4 + 56 * (c + c) ^ 2 - 7), by ring⟩
      omega
    · exact h
  obtain ⟨c, hc⟩ := id hodd
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = 2 * a0.x := ⟨_, rfl⟩
  have hz6 : 6 ≤ z := by omega
  have hz4 : z % 4 = 2 := by omega
  have hFpos : 0 < F z := F_pos (by omega)
  have hGpos : 0 < G z := G_pos (by omega)
  have hFn : ((F z).natAbs : ℤ) = F z := Int.natAbs_of_nonneg hFpos.le
  have hGn : ((G z).natAbs : ℤ) = G z := Int.natAbs_of_nonneg hGpos.le
  have e : ((4 * k * (k + 1) : ℕ) : ℤ) = (a0.x ^ 2 - 1) * F z ^ 2 * G z ^ 2 := by
    rw [hz, ← cheb_seven_sq_sub_one, hx]; push_cast; ring
  -- prime factors of `F(z)` and `G(z)`
  have hFp : ∀ p : ℕ, p.Prime → p ∣ (F z).natAbs → p ∈ S7 := by
    intro p hp hpF
    have hpZ : (p : ℤ) ∣ F z := Int.natCast_dvd.2 hpF
    have h4 : p ∣ 4 * k * (k + 1) := by
      have : (p : ℤ) ∣ ((4 * k * (k + 1) : ℕ) : ℤ) := by
        rw [e]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow hpZ two_ne_zero) _) _
      exact_mod_cast this
    rcases Index9.prime_dvd_four_mul hp h4 with rfl | h
    · exfalso
      obtain ⟨m, hm⟩ := F_odd z
      obtain ⟨m', hm'⟩ := hpZ
      push_cast at hm'
      omega
    · exact prime_dvd_F p hp (hsm p hp h) z hpZ
  have hGp : ∀ p : ℕ, p.Prime → p ∣ (G z).natAbs → p ∈ S7 := by
    intro p hp hpG
    have hpZ : (p : ℤ) ∣ G z := Int.natCast_dvd.2 hpG
    have h4 : p ∣ 4 * k * (k + 1) := by
      have : (p : ℤ) ∣ ((4 * k * (k + 1) : ℕ) : ℤ) := by
        rw [e]
        exact Dvd.dvd.mul_left (dvd_pow hpZ two_ne_zero) _
      exact_mod_cast this
    rcases Index9.prime_dvd_four_mul hp h4 with rfl | h
    · exfalso
      obtain ⟨m, hm⟩ := G_odd z
      obtain ⟨m', hm'⟩ := hpZ
      push_cast at hm'
      omega
    · exact prime_dvd_G p hp (hsm p hp h) z hpZ
  -- squarefree parts
  obtain ⟨-, y, hy⟩ :=
    (sqfreePart_eq_iff (d := sqfreePart (F z).natAbs) (Int.natAbs_ne_zero.2 hFpos.ne')).1 rfl
  obtain ⟨-, y', hy'⟩ :=
    (sqfreePart_eq_iff (d := sqfreePart (G z).natAbs) (Int.natAbs_ne_zero.2 hGpos.ne')).1 rfl
  have hF8 : (F z).natAbs % 8 = 7 := by have := F_mod_eight hz4; omega
  have hG8 : (G z).natAbs % 8 = 1 := by have := G_mod_eight hz4; omega
  have ha8 := sqfree_mod_eight _ _ y 7 hy hF8 (by decide)
  have hb8 := sqfree_mod_eight _ _ y' 1 hy' hG8 (by decide)
  have hcop : Nat.Coprime (sqfreePart (F z).natAbs) (sqfreePart (G z).natAbs) :=
    Nat.Coprime.coprime_dvd_left ⟨y ^ 2, hy⟩ (Nat.Coprime.coprime_dvd_right ⟨y' ^ 2, hy'⟩
      (Int.isCoprime_iff_gcd_eq_one.1 (F_G_coprime z)))
  -- the descent
  obtain ⟨hKF, hKG⟩ := hK z (by omega)
  obtain ⟨selF, wF, hselF, hprF, heqF⟩ := hKF fun p hp hpa => hFp p hp (hpa.trans ⟨y ^ 2, hy⟩)
  obtain ⟨selG, wG, hselG, hprG, heqG⟩ := hKG fun p hp hpb => hGp p hp (hpb.trans ⟨y' ^ 2, hy'⟩)
  have hzz : (z : R) = ((z % 8 : ℤ) : R) + 8 * ((z / 8 : ℤ) : R) := by
    have : z = z % 8 + 8 * (z / 8) := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → R) this
  have h71 := hcheck selF selG hselF hselG (by rw [hprF, hprG]; exact hcop)
    (by rw [hprF]; exact ha8) (by rw [hprG]; exact hb8)
    ⟨z % 8, by omega, ⟨wF, -((z / 8 : ℤ) : R), by linear_combination heqF - hzz⟩,
      ⟨wG, -((z / 8 : ℤ) : R), by linear_combination heqG - hzz⟩⟩
    (fun q _ => ⟨(z : ZMod q), fun r hr =>
      ⟨⟨evalHom r hr wF, by
          have := congrArg (evalHom r hr) heqF
          simpa [evalHom_θ, evalHom_delta] using this⟩,
        ⟨evalHom r hr wG, by
          have := congrArg (evalHom r hr) heqG
          simpa [evalHom_θ, evalHom_delta] using this⟩⟩⟩)
  -- the curve
  have h7 : sqfreePart (F z).natAbs = 7 := by rw [← hprF]; exact h71.1
  rw [h7] at hy
  have hFy : F z = 7 * (y : ℤ) ^ 2 := by
    have : ((F z).natAbs : ℤ) = 7 * (y : ℤ) ^ 2 := by exact_mod_cast hy
    linarith
  obtain ⟨hX, -⟩ := hE (7 * z) (49 * y) (by
    have := congrArg (Int.cast : ℤ → ℚ) hFy
    unfold F at this
    push_cast at this ⊢
    linear_combination (-343 : ℚ) * this)
  have hz2 : (z : ℚ) = 2 := by linarith
  have : z = 2 := by exact_mod_cast hz2
  omega

end PellIndex.Index7

namespace PellIndex

/-- `a(7) = 239`, assuming the cubic-field input, the finite check and the curve input. -/
theorem a_seven (hK : Index7.CubicFieldData) (hcheck : Index7.Index7FiniteCheck)
    (hE : Index7.RankZeroCurve) : a 7 = 239 :=
  a_eq 57121 (by norm_num) pellIndex_57121 maxPrimeFac_57121
    (Index7.index7_lower_bound hK hcheck hE)

end PellIndex
