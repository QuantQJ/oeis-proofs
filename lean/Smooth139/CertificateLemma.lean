/-
The certificate lemma for consecutive smooth numbers, in exact integer form.

This file formalizes Section 3 of "Unconditional Completeness Certificates for Consecutive
Smooth Numbers" (Zenodo record 24842341), in the form checked by the artifact's
`height-certificate/replay.py`.

Data: primes `p i` (`i : Fin n`), weights `w i` with `2 ^ w i ≤ p i ^ 8`, integers `a i` with
`|a i - C * log (p i)| ≤ 1/2`, and an integer matrix `T`.  The lattice basis `latticeBasis w a`
has, in column `i`, the entry `w i` in row `i` and `a i` in the last row.  `certGram w a T` is the
integer Gram matrix `(B T)ᵀ (B T)`, and `leadingMinor G j` is its `j`-th leading principal minor
`Δ_j` (`Δ_0 = 1`).

Main results:

* `lt_sum_sq_mulVec`: if `Q * Δ_j < Δ_{j+1}` for all `j < n`, every nonzero integer combination of
  the columns has squared norm larger than `Q`.
* `certificate_lattice`: the same for the lattice `B ℤ^n`, when moreover `det T = ± 1`.
* `certificate_lemma`: if `IsCertificate w a (Q(L)) T` holds, where
  `Q(L) = 2 (8 L) ^ 2 + (1 + 2 L) ^ 2`, then every `k ∈ T(S)` with `log₂ (k + 1) ≤ L` has `k < C`.
* `logb_two_succ_le_size`: after `k < C`, the bit length of `C` bounds `log₂ (k + 1)`.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Smooth139.PellReduction

namespace Smooth139

open Matrix Finset

/-! ### Leading principal minors and the lattice bound -/

section Lattice

variable {n : ℕ}

/-- The `j`-th leading principal minor `Δ_j` of an integer `n × n` matrix (`Δ_0 = 1`). -/
def leadingMinor (G : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) : ℤ :=
  if h : j ≤ n then (G.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0

lemma leadingMinor_zero (G : Matrix (Fin n) (Fin n) ℤ) : leadingMinor G 0 = 1 := by
  simp [leadingMinor]

lemma leadingMinor_of_le (G : Matrix (Fin n) (Fin n) ℤ) {j : ℕ} (h : j ≤ n) :
    leadingMinor G j = (G.submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  simp [leadingMinor, h]

/-- A sum over `Fin n` of a function vanishing at indices `≥ m` is a sum over `Fin m`. -/
lemma sum_eq_sum_castLE {m : ℕ} (h : m ≤ n) (f : Fin n → ℤ)
    (hf : ∀ k : Fin n, m ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin m, f (Fin.castLE h k) := by
  have h1 : ∑ k : Fin m, f (Fin.castLE h k) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), f k := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply hf
  by_contra hlt
  rw [not_le] at hlt
  exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

lemma mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι] {m : ℕ} (A : Matrix ι (Fin m) ℤ)
    (x y : Fin m → ℤ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- **Lattice bound from leading principal minors.**  Let `M` be an integer matrix with `n`
columns and Gram matrix `G = Mᵀ M`.  If `Q ≥ 0` and `Q * Δ_j < Δ_{j+1}` for all `j < n`, then
`‖M c‖² > Q` for every nonzero integer vector `c`. -/
theorem lt_sum_sq_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι (Fin n) ℤ) (Q : ℤ) (hQ : 0 ≤ Q)
    (hmin : ∀ j < n, Q * leadingMinor (Mᵀ * M) j < leadingMinor (Mᵀ * M) (j + 1))
    (c : Fin n → ℤ) (hc : c ≠ 0) : Q < ∑ i, (M *ᵥ c) i ^ 2 := by
  set G := Mᵀ * M with hG
  have hpos : ∀ j, j ≤ n → 0 < leadingMinor G j := by
    intro j
    induction j with
    | zero => intro _; rw [leadingMinor_zero]; exact one_pos
    | succ j ih =>
      intro hj
      have h1 := hmin j (by omega)
      have h2 := ih (by omega)
      nlinarith
  -- the last nonzero coefficient
  obtain ⟨m₀, hm₀, hlast⟩ : ∃ m₀ : Fin n, c m₀ ≠ 0 ∧ ∀ k : Fin n, m₀ < k → c k = 0 := by
    have hne : (Finset.univ.filter fun k => c k ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hc
      funext k
      rw [Pi.zero_apply]
      by_contra hk
      have hmem : k ∈ (Finset.univ.filter fun k => c k ≠ 0) := by simp [hk]
      rw [h] at hmem
      simp at hmem
    refine ⟨_, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun k hk => ?_⟩
    by_contra hck
    have hle := Finset.le_max' (Finset.univ.filter fun k => c k ≠ 0) k (by simp [hck])
    exact absurd hk (not_lt.mpr hle)
  obtain ⟨m, hm⟩ : ∃ m, m = m₀.val := ⟨_, rfl⟩
  have hmn : m + 1 ≤ n := by have := m₀.isLt; omega
  set e : Fin (m + 1) → Fin n := Fin.castLE hmn with he
  set Mm : Matrix ι (Fin (m + 1)) ℤ := M.submatrix id e with hMm
  set H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Mmᵀ * Mm with hH
  have hHG : H = G.submatrix e e := by
    ext i j
    simp [H, G, Mm, Matrix.mul_apply]
  have hdet : H.det = leadingMinor G (m + 1) := by
    rw [leadingMinor_of_le G hmn, hHG]
  have hsub : (H.submatrix Fin.castSucc Fin.castSucc).det = leadingMinor G m := by
    rw [leadingMinor_of_le G (by omega : m ≤ n), hHG]
    rfl
  set c' : Fin (m + 1) → ℤ := fun i => c (e i) with hc'
  have hclast : c' (Fin.last m) = c m₀ := by
    have : e (Fin.last m) = m₀ := Fin.ext (by simp [he, hm])
    simp [hc', this]
  have hv : M *ᵥ c = Mm *ᵥ c' := by
    funext i
    simp only [mulVec, dotProduct]
    refine sum_eq_sum_castLE hmn (fun k => M i k * c k) fun k hk => ?_
    rw [hlast k (by rw [Fin.lt_def]; omega), mul_zero]
  set u : Fin (m + 1) → ℤ := (adjugate H) *ᵥ (Pi.single (Fin.last m) 1) with hu
  have hHu : H *ᵥ u = H.det • Pi.single (Fin.last m) (1 : ℤ) := by
    rw [hu, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hulast : u (Fin.last m) = leadingMinor G m := by
    have h1 : u (Fin.last m) = adjugate H (Fin.last m) (Fin.last m) := by
      simp [hu]
    rw [h1, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, hsub]
    have : ((-1 : ℤ)) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 :=
      Even.neg_one_pow ⟨_, rfl⟩
    rw [this, one_mul]
  have key1 : (Mm *ᵥ c') ⬝ᵥ (Mm *ᵥ u) = H.det * c m₀ := by
    rw [mulVec_dotProduct_mulVec, ← hH, hHu, dotProduct_smul, dotProduct_single, hclast]
    simp [mul_comm]
  have key2 : (Mm *ᵥ u) ⬝ᵥ (Mm *ᵥ u) = H.det * leadingMinor G m := by
    rw [mulVec_dotProduct_mulVec, ← hH, hHu, dotProduct_smul, dotProduct_single, hulast]
    simp [mul_comm]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Mm *ᵥ c') (Mm *ᵥ u)
  have e1 : ∑ i, (Mm *ᵥ c') i * (Mm *ᵥ u) i = H.det * c m₀ := key1
  have e2 : ∑ i, (Mm *ᵥ u) i ^ 2 = H.det * leadingMinor G m := by
    rw [← key2]
    simp [dotProduct, sq]
  rw [e1, e2, ← hv, hdet] at hCS
  have hD1 := hpos (m + 1) hmn
  have hD0 := hpos m (by omega)
  have hQD := hmin m (by omega)
  have hcm : 1 ≤ c m₀ ^ 2 := by
    have : 0 < c m₀ ^ 2 := by positivity
    omega
  by_contra hcon
  rw [not_lt] at hcon
  set N := ∑ i, (M *ᵥ c) i ^ 2 with hN
  set D1 := leadingMinor G (m + 1) with hD1'
  set D0 := leadingMinor G m with hD0'
  have h3 : N * D0 < D1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcon hD0.le) hQD
  have h4 : D1 * D1 ≤ (D1 * c m₀) ^ 2 := by nlinarith
  have h5 : N * (D1 * D0) < D1 * D1 := by nlinarith
  linarith

/-- The lattice basis of Section 3: column `i` has `w i` in row `i`, `a i` in the last row and
zeros elsewhere. -/
def latticeBasis (w a : Fin n → ℤ) : Matrix (Fin n ⊕ Unit) (Fin n) ℤ :=
  Matrix.of (Sum.elim (fun i j => if i = j then w j else 0) (fun _ j => a j))

/-- The integer Gram matrix `(B T)ᵀ (B T)` of the transformed basis. -/
def certGram (w a : Fin n → ℤ) (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (latticeBasis w a * T)ᵀ * (latticeBasis w a * T)

lemma sum_sq_latticeBasis_mulVec (w a z : Fin n → ℤ) :
    ∑ i, (latticeBasis w a *ᵥ z) i ^ 2 = ∑ i, (w i * z i) ^ 2 + (∑ i, a i * z i) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp [latticeBasis, mulVec, dotProduct]

/-- The integer certificate conditions verified by `replay.py`: `T` is unimodular and the leading
principal minors of the Gram matrix satisfy `Q * Δ_j < Δ_{j+1}` for `0 ≤ j < n`. -/
structure IsCertificate (w a : Fin n → ℤ) (Q : ℤ) (T : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimodular : T.det = 1 ∨ T.det = -1
  minors : ∀ j < n, Q * leadingMinor (certGram w a T) j < leadingMinor (certGram w a T) (j + 1)

/-- **Certificate lemma, lattice form.**  Under the certificate conditions every nonzero
lattice vector `B z` has squared norm larger than `Q`. -/
theorem certificate_lattice {w a : Fin n → ℤ} {Q : ℤ} {T : Matrix (Fin n) (Fin n) ℤ}
    (hQ : 0 ≤ Q) (cert : IsCertificate w a Q T) (z : Fin n → ℤ) (hz : z ≠ 0) :
    Q < ∑ i, (w i * z i) ^ 2 + (∑ i, a i * z i) ^ 2 := by
  have hunit : IsUnit T.det := by
    rcases cert.unimodular with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
  set c := T⁻¹ *ᵥ z with hc
  have hTc : T *ᵥ c = z := by
    rw [hc, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hc0 : c ≠ 0 := by
    intro h
    apply hz
    rw [← hTc, h, mulVec_zero]
  have := lt_sum_sq_mulVec (latticeBasis w a * T) Q hQ cert.minors c hc0
  rwa [← mulVec_mulVec, hTc, sum_sq_latticeBasis_mulVec] at this

end Lattice

/-! ### The certificate lemma for smooth pairs -/

section NumberTheory

variable {n : ℕ}

/-- `Q(L) = 2 (8 L) ^ 2 + (1 + 2 L) ^ 2`. -/
def Qbound (L : ℕ) : ℤ := 2 * (8 * (L : ℤ)) ^ 2 + (1 + 2 * (L : ℤ)) ^ 2

lemma Qbound_nonneg (L : ℕ) : 0 ≤ Qbound L := by unfold Qbound; positivity

lemma log_eq_sum_factorization (p : Fin n → ℕ) (hinj : Function.Injective p) {m : ℕ}
    (hm : m ∈ Nat.factoredNumbers (Finset.univ.image p)) :
    Real.log m = ∑ i, (m.factorization (p i) : ℝ) * Real.log (p i) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
    ← Finset.sum_image (f := fun q => (m.factorization q : ℝ) * Real.log q) (s := Finset.univ)
      (g := p) (fun i _ j _ h => hinj h)]
  apply Finset.sum_subset
  · rw [Nat.support_factorization]
    exact Nat.primeFactors_subset_of_mem_factoredNumbers hm
  · intro q _ hq
    rw [Finsupp.notMem_support_iff.mp hq]
    simp

lemma logb_eq_sum_factorization (p : Fin n → ℕ) (hinj : Function.Injective p) {m : ℕ}
    (hm : m ∈ Nat.factoredNumbers (Finset.univ.image p)) :
    Real.logb 2 m = ∑ i, (m.factorization (p i) : ℝ) * Real.logb 2 (p i) := by
  unfold Real.logb
  rw [log_eq_sum_factorization p hinj hm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Certificate lemma (Section 3).**  Let `p` enumerate the primes of `S`, let
`2 ^ w i ≤ p i ^ 8` (so `w i ≤ 8 log₂ (p i)`), let `|a i - C log (p i)| ≤ 1/2`, and let `T`
satisfy the integer certificate conditions for `Q(L)`.  Then every `k ∈ T(S)` with
`log₂ (k + 1) ≤ L` satisfies `k < C`. -/
theorem certificate_lemma (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (w : Fin n → ℕ) (a : Fin n → ℤ) (C L : ℕ)
    (hw : ∀ i, 2 ^ w i ≤ p i ^ 8)
    (ha : ∀ i, |(a i : ℝ) - C * Real.log (p i)| ≤ 1 / 2)
    (T : Matrix (Fin n) (Fin n) ℤ)
    (cert : IsCertificate (fun i => (w i : ℤ)) a (Qbound L) T)
    {k : ℕ} (hk : k ∈ smoothPairs (Finset.univ.image p))
    (hL : Real.logb 2 ((k : ℝ) + 1) ≤ L) : k < C := by
  by_contra hkC
  rw [not_lt] at hkC
  have hkpos := pos_of_mem_smoothPairs hk
  set x : Fin n → ℕ := fun i => (k + 1).factorization (p i) with hx
  set y : Fin n → ℕ := fun i => k.factorization (p i) with hy
  have hxy : ∀ i, x i = 0 ∨ y i = 0 := by
    intro i
    by_contra h
    rw [not_or] at h
    have h1 : p i ∣ k + 1 := Nat.dvd_of_factorization_pos h.1
    have h2 : p i ∣ k := Nat.dvd_of_factorization_pos h.2
    have h3 : p i ∣ 1 := (Nat.dvd_add_right h2).mp h1
    exact (hp i).one_lt.ne' (Nat.dvd_one.mp h3)
  set z : Fin n → ℤ := fun i => (x i : ℤ) - y i with hz
  have hz0 : z ≠ 0 := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : k + 1 ≠ 1)
    have hqS := mem_of_prime_dvd_factoredNumbers hk.2 hq hqd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hqS
    have hxi : 0 < x i := hq.factorization_pos_of_dvd (by omega) hqd
    intro h
    have h0 := congrFun h i
    rcases hxy i with h' | h'
    · omega
    · simp only [hz, h', Pi.zero_apply] at h0
      omega
  have hlt := certificate_lattice (Qbound_nonneg L) cert z hz0
  -- logarithms
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hℓ : ∀ i, 1 ≤ Real.logb 2 (p i) := by
    intro i
    rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast (hp i).pos)]
    simpa using (show (2 : ℝ) ≤ p i by exact_mod_cast (hp i).two_le)
  have hwℓ : ∀ i, (w i : ℝ) ≤ 8 * Real.logb 2 (p i) := by
    intro i
    have h1 : ((2 : ℝ)) ^ w i ≤ (p i : ℝ) ^ 8 := by exact_mod_cast hw i
    have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h2
    simpa using h2
  have hSx : ∑ i, (x i : ℝ) * Real.logb 2 (p i) = Real.logb 2 ((k : ℝ) + 1) := by
    have := logb_eq_sum_factorization p hinj hk.2
    rw [← this]; push_cast; rfl
  have hSy : ∑ i, (y i : ℝ) * Real.logb 2 (p i) = Real.logb 2 (k : ℝ) :=
    (logb_eq_sum_factorization p hinj hk.1).symm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hSyL : Real.logb 2 (k : ℝ) ≤ L :=
    le_trans (Real.logb_le_logb_of_le one_lt_two hkR (by linarith)) hL
  have hSy0 : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hkpos)
  have hSx0 : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- the weighted coordinates
  have hwx : ∑ i, ((w i : ℝ) * x i) ^ 2 ≤ (8 * (L : ℝ)) ^ 2 := by
    have h1 : ∑ i, ((w i : ℝ) * x i) ^ 2 ≤ (∑ i, (w i : ℝ) * x i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    have h2 : ∑ i, (w i : ℝ) * x i ≤ 8 * Real.logb 2 ((k : ℝ) + 1) := by
      rw [← hSx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hwℓ i) (Nat.cast_nonneg (x i))
      linarith
    have h3 : 0 ≤ ∑ i, (w i : ℝ) * x i := Finset.sum_nonneg fun i _ => by positivity
    calc ∑ i, ((w i : ℝ) * x i) ^ 2 ≤ (∑ i, (w i : ℝ) * x i) ^ 2 := h1
      _ ≤ (8 * (L : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ h3
          linarith
  have hwy : ∑ i, ((w i : ℝ) * y i) ^ 2 ≤ (8 * (L : ℝ)) ^ 2 := by
    have h1 : ∑ i, ((w i : ℝ) * y i) ^ 2 ≤ (∑ i, (w i : ℝ) * y i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    have h2 : ∑ i, (w i : ℝ) * y i ≤ 8 * Real.logb 2 (k : ℝ) := by
      rw [← hSy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hwℓ i) (Nat.cast_nonneg (y i))
      linarith
    have h3 : 0 ≤ ∑ i, (w i : ℝ) * y i := Finset.sum_nonneg fun i _ => by positivity
    calc ∑ i, ((w i : ℝ) * y i) ^ 2 ≤ (∑ i, (w i : ℝ) * y i) ^ 2 := h1
      _ ≤ (8 * (L : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ h3
          linarith
  have hfirst : ∑ i, (((w i : ℤ) * z i : ℤ) : ℝ) ^ 2 ≤ 2 * (8 * (L : ℝ)) ^ 2 := by
    have : ∑ i, (((w i : ℤ) * z i : ℤ) : ℝ) ^ 2 =
        ∑ i, ((w i : ℝ) * x i) ^ 2 + ∑ i, ((w i : ℝ) * y i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hxy i with h | h <;> simp only [hz, h] <;> push_cast <;> ring
    rw [this]
    linarith
  -- the last coordinate
  have hlast : |((∑ i, a i * z i : ℤ) : ℝ)| ≤ 1 + 2 * (L : ℝ) := by
    have hsplit : ((∑ i, a i * z i : ℤ) : ℝ) =
        ∑ i, ((a i : ℝ) - C * Real.log (p i)) * (z i : ℝ) +
          C * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      have e1 : Real.log ((k : ℝ) + 1) = ∑ i, (x i : ℝ) * Real.log (p i) := by
        have := log_eq_sum_factorization p hinj hk.2
        rw [← this]; push_cast; rfl
      have e2 : Real.log (k : ℝ) = ∑ i, (y i : ℝ) * Real.log (p i) :=
        log_eq_sum_factorization p hinj hk.1
      rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hz]
      push_cast
      ring
    have hδ0 : 0 ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      have := Real.log_le_log hkR (by linarith : (k : ℝ) ≤ k + 1)
      linarith
    have hδ1 : (C : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
      have h1 : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (((k : ℝ) + 1) / k) := by
        rw [Real.log_div (by linarith) hkR.ne']
      have h2 : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
      have hCk : (C : ℝ) ≤ k := by exact_mod_cast hkC
      have hCR : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      calc (C : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ C * (1 / k) := by
            apply mul_le_mul_of_nonneg_left _ hCR
            rw [h1]; linarith
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hkR]
            exact hCk
    have hround : |∑ i, ((a i : ℝ) - C * Real.log (p i)) * (z i : ℝ)| ≤ L := by
      have h1 : |∑ i, ((a i : ℝ) - C * Real.log (p i)) * (z i : ℝ)| ≤
          ∑ i, |((a i : ℝ) - C * Real.log (p i)) * (z i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i, |((a i : ℝ) - C * Real.log (p i)) * (z i : ℝ)| ≤
          ∑ i, (1 / 2 : ℝ) * ((x i : ℝ) * Real.logb 2 (p i) + (y i : ℝ) * Real.logb 2 (p i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hzi : |(z i : ℝ)| ≤ (x i : ℝ) + y i := by
          simp only [hz]
          push_cast
          rw [abs_le]
          constructor <;> linarith [(Nat.cast_nonneg (x i) : (0 : ℝ) ≤ x i),
            (Nat.cast_nonneg (y i) : (0 : ℝ) ≤ y i)]
        have hxi : (x i : ℝ) ≤ (x i : ℝ) * Real.logb 2 (p i) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (hℓ i)
        have hyi : (y i : ℝ) ≤ (y i : ℝ) * Real.logb 2 (p i) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (hℓ i)
        calc |(a i : ℝ) - C * Real.log (p i)| * |(z i : ℝ)| ≤ (1 / 2) * ((x i : ℝ) + y i) :=
              mul_le_mul (ha i) hzi (abs_nonneg _) (by norm_num)
          _ ≤ _ := by linarith
      have h3 : ∑ i, (1 / 2 : ℝ) * ((x i : ℝ) * Real.logb 2 (p i) +
          (y i : ℝ) * Real.logb 2 (p i)) =
          (1 / 2) * (Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (k : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hSx, hSy]
      linarith
    rw [hsplit, abs_le]
    rw [abs_le] at hround
    constructor <;> nlinarith [hround.1, hround.2]
  have hlast2 : ((∑ i, a i * z i : ℤ) : ℝ) ^ 2 ≤ (1 + 2 * (L : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlast 2
  have htotal : ((∑ i, ((w i : ℤ) * z i) ^ 2 + (∑ i, a i * z i) ^ 2 : ℤ) : ℝ) ≤
      ((Qbound L : ℤ) : ℝ) := by
    unfold Qbound
    push_cast
    push_cast at hfirst hlast2
    linarith
  have : (∑ i, ((w i : ℤ) * z i) ^ 2 + (∑ i, a i * z i) ^ 2 : ℤ) ≤ Qbound L := by
    exact_mod_cast htotal
  exact absurd hlt (not_lt.mpr this)

/-- After a certificate has given `k < C`, the bit length of `C` is the next bound for
`log₂ (k + 1)`. -/
theorem logb_two_succ_le_size {k C : ℕ} (h : k < C) :
    Real.logb 2 ((k : ℝ) + 1) ≤ (Nat.size C : ℕ) := by
  have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.size C := by
    have : k + 1 ≤ 2 ^ Nat.size C := le_trans h (Nat.lt_size_self C).le
    exact_mod_cast this
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

end NumberTheory

end Smooth139

#print axioms Smooth139.lt_sum_sq_mulVec
#print axioms Smooth139.certificate_lattice
#print axioms Smooth139.certificate_lemma
#print axioms Smooth139.logb_two_succ_le_size
