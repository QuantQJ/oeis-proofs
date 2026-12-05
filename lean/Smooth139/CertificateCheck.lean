/-
A kernel-evaluable checker for the certificate conditions.

`IsCertificate w a Q T` (file `CertificateLemma`) asks for `det T = ± 1` and for inequalities
between the leading principal minors of the Gram matrix.  This file provides a Boolean function
`certCheck` on integer matrices given as lists of rows, and proves that `certCheck = true`
implies `IsCertificate`.

Determinants are obtained from a triangular witness: if `Lw` is lower triangular with diagonal
`d 0 = 1, d 1, …, d (n-1)`, all nonzero, and `Lw * A` is upper triangular with diagonal
`d 1, …, d n`, then the `m`-th leading principal minor of `A` is `d m` for every `m ≤ n`
(`leadingMinor_eq_of_witness`).  The witness is computed by fraction-free elimination
(`bareissL`); only the stated properties of its output are used, and they are tested by
`witnessOK`.

Main results:

* `leadingMinor_eq_of_witness`, `witnessOK_sound`: leading principal minors from a witness.
* `certCheck_sound`: `certCheck n w a Q T = true → IsCertificate … Q (toMat n T)`.
* `instanceCheck_sound`: `instanceCheck C fuel L T = true → CertificateInstance C L`, where the
  integers `a i` are the roundings of `C log p_i` computed and certified by `roundOne`.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import Smooth139.CertificateLemma
import Smooth139.LogEnclosure
import Smooth139.Completeness

namespace Smooth139

open Matrix Finset

/-! ### Leading principal minors from a triangular witness -/

section Witness

variable {n : ℕ}

lemma leadingMinor_self (A : Matrix (Fin n) (Fin n) ℤ) : leadingMinor A n = A.det := by
  rw [leadingMinor_of_le A le_rfl]
  congr 1

/-- If `Lw` is lower triangular with diagonal `d 0, …, d (n-1)` and `Lw * A` is upper triangular
with diagonal `d 1, …, d n`, where `d 0 = 1` and `d i ≠ 0` for `i < n`, then the leading
principal minors of `A` are `d 0, …, d n`. -/
theorem leadingMinor_eq_of_witness (A Lw : Matrix (Fin n) (Fin n) ℤ) (d : ℕ → ℤ) (hd0 : d 0 = 1)
    (hL : ∀ i j : Fin n, i < j → Lw i j = 0)
    (hU : ∀ i j : Fin n, j < i → (Lw * A) i j = 0)
    (hLd : ∀ i : Fin n, Lw i i = d i)
    (hUd : ∀ i : Fin n, (Lw * A) i i = d (i + 1))
    (hne : ∀ i, i < n → d i ≠ 0) :
    ∀ m, m ≤ n → leadingMinor A m = d m := by
  intro m hm
  rw [leadingMinor_of_le A hm]
  set e : Fin m → Fin n := Fin.castLE hm with he
  have hmul : (Lw * A).submatrix e e = Lw.submatrix e e * A.submatrix e e := by
    ext i j
    simp only [submatrix_apply, mul_apply]
    refine sum_eq_sum_castLE hm (fun k => Lw (e i) k * A k (e j)) fun k hk => ?_
    have hlt : e i < k := by
      rw [Fin.lt_def]
      have : (e i).val = i.val := rfl
      omega
    rw [hL (e i) k hlt, zero_mul]
  have hdetU : ((Lw * A).submatrix e e).det = ∏ i : Fin m, d (i + 1) := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_congr rfl fun i _ => hUd (e i)
    · intro i j hij
      exact hU (e i) (e j) hij
  have hdetL : (Lw.submatrix e e).det = ∏ i : Fin m, d i := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_congr rfl fun i _ => hLd (e i)
    · intro i j hij
      exact hL (e i) (e j) hij
  have hdet := congrArg det hmul
  rw [det_mul, hdetU, hdetL, Fin.prod_univ_eq_prod_range (fun i => d (i + 1)) m,
    Fin.prod_univ_eq_prod_range d m] at hdet
  have htel : ∏ i ∈ Finset.range m, d (i + 1) = (∏ i ∈ Finset.range m, d i) * d m := by
    have h1 := Finset.prod_range_succ' d m
    have h2 := Finset.prod_range_succ d m
    rw [hd0, mul_one] at h1
    rw [← h1, h2]
  have hP : ∏ i ∈ Finset.range m, d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hne i (by have := Finset.mem_range.mp hi; omega)
  exact mul_left_cancel₀ hP (by rw [← hdet, htel])

end Witness

/-! ### Matrices as lists of rows -/

/-- `f 0 + … + f (n-1)`. -/
def sumTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

lemma sumTo_eq (n : ℕ) (f : ℕ → ℤ) : sumTo n f = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, Fin.sum_univ_castSucc]; simp

/-- `f 0 && … && f (n-1)`. -/
def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allTo n f && f n

lemma allTo_eq_true {n : ℕ} {f : ℕ → Bool} : allTo n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- The `(i, j)` entry of a matrix given as a list of rows (`0` outside the list). -/
def ent (A : List (List ℤ)) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- The `n × n` matrix with the entries of a list of rows. -/
def toMat (n : ℕ) (A : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ent A i j

/-- The list `[f 0, …, f (n-1)]`. -/
def tab (n : ℕ) (f : ℕ → ℤ) : List ℤ := (List.range n).map f

/-- The list of rows of the `n × n` matrix with entries `f i j`. -/
def tab2 (n : ℕ) (f : ℕ → ℕ → ℤ) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map (f i)

lemma getD_tab {n i : ℕ} (f : ℕ → ℤ) (hi : i < n) : (tab n f).getD i 0 = f i := by
  simp [tab, List.getD_eq_getElem?_getD, hi]

lemma ent_tab2 {n i j : ℕ} (f : ℕ → ℕ → ℤ) (hi : i < n) (hj : j < n) :
    ent (tab2 n f) i j = f i j := by
  simp [ent, tab2, List.getD_eq_getElem?_getD, hi, hj]

/-- The `(i, j)` entry of the product of two `n × n` matrices given as lists of rows. -/
def mulEnt (n : ℕ) (L A : List (List ℤ)) (i j : ℕ) : ℤ := sumTo n fun k => ent L i k * ent A k j

lemma toMat_mul_apply (n : ℕ) (L A : List (List ℤ)) (i j : Fin n) :
    (toMat n L * toMat n A) i j = mulEnt n L A i j := by
  simp [mulEnt, sumTo_eq, toMat, Matrix.mul_apply]

/-- The values `d 0 = 1`, `d (m+1) = (L * A) m m` read off from a witness. -/
def dval (n : ℕ) (L A : List (List ℤ)) : ℕ → ℤ
  | 0 => 1
  | m + 1 => mulEnt n L A m m

/-- The test that `L` is a triangular witness for the leading principal minors of `A`. -/
def witnessOK (n : ℕ) (L A : List (List ℤ)) : Bool :=
  allTo n fun i =>
    (ent L i i == dval n L A i) && (ent L i i != 0) &&
    allTo n fun j =>
      if j < i then mulEnt n L A i j == 0 else if i < j then ent L i j == 0 else true

theorem witnessOK_sound {n : ℕ} {L A : List (List ℤ)} (h : witnessOK n L A = true) :
    ∀ m, m ≤ n → leadingMinor (toMat n A) m = dval n L A m := by
  rw [witnessOK, allTo_eq_true] at h
  have h' : ∀ i, i < n → ent L i i = dval n L A i ∧ ent L i i ≠ 0 ∧
      ∀ j, j < n → (j < i → mulEnt n L A i j = 0) ∧ (i < j → ent L i j = 0) := by
    intro i hi
    have hi' := h i hi
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, allTo_eq_true] at hi'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi'
    refine ⟨h1, h2, fun j hj => ⟨fun hji => ?_, fun hij => ?_⟩⟩
    · have := h3 j hj
      simpa [hji] using this
    · have := h3 j hj
      simpa [hij, Nat.lt_asymm hij] using this
  refine leadingMinor_eq_of_witness (toMat n A) (toMat n L) (dval n L A) rfl ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    exact ((h' i i.isLt).2.2 j j.isLt).2 hij
  · intro i j hji
    rw [toMat_mul_apply]
    exact ((h' i i.isLt).2.2 j j.isLt).1 hji
  · intro i
    exact (h' i i.isLt).1
  · intro i
    rw [toMat_mul_apply]
    rfl
  · intro i hi
    rw [← (h' i hi).1]
    exact (h' i hi).2.1

/-! ### Fraction-free elimination

`bareissL n A` runs fraction-free forward elimination on `[A | 1]` and returns the right-hand
block.  No property of this function is proved; its output is tested by `witnessOK`. -/

/-- Eliminate the leading entry `c` of a row against the pivot row `p :: piv`. -/
def elimRow (prev p : ℤ) (piv : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: rs => List.zipWith (fun x y => (p * y - c * x) / prev) piv rs

/-- Fraction-free forward elimination; each processed row loses its leading zeros. -/
def bareissAux : ℕ → ℤ → List (List ℤ) → List (List ℤ)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | _ + 1, _, [] :: _ => []
  | fuel + 1, prev, (p :: ps) :: rest =>
      (p :: ps) :: bareissAux fuel p (rest.map (elimRow prev p ps))

/-- The candidate witness for the `n × n` matrix `A`. -/
def bareissL (n : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  let aug := (List.range n).map fun i => A.getD i [] ++ tab n fun j => if j = i then 1 else 0
  let out := bareissAux n 1 aug
  (List.range n).map fun i => (out.getD i []).drop (n - i)

/-! ### The certificate checker -/

/-- The rows of the Gram matrix `(B T)ᵀ (B T)`, for `B = latticeBasis w a`. -/
def gramList (n : ℕ) (w a : List ℤ) (T : List (List ℤ)) : List (List ℤ) :=
  let M : List (List ℤ) := tab2 n fun i j => w.getD i 0 * ent T i j
  let last : List ℤ := tab n fun j => sumTo n fun i => a.getD i 0 * ent T i j
  tab2 n fun i j => (sumTo n fun k => ent M k i * ent M k j) + last.getD i 0 * last.getD j 0

lemma certGram_toMat (n : ℕ) (w a : List ℤ) (T : List (List ℤ)) :
    certGram (fun i : Fin n => w.getD i 0) (fun i : Fin n => a.getD i 0) (toMat n T) =
      toMat n (gramList n w a T) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [toMat, gramList, of_apply]
  rw [ent_tab2 _ hi hj, getD_tab _ hi, getD_tab _ hj, sumTo_eq, sumTo_eq, sumTo_eq]
  simp only [certGram, latticeBasis, Matrix.mul_apply, Matrix.transpose_apply, of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ent_tab2 _ k.isLt hi, ent_tab2 _ k.isLt hj]
    simp

/-- The certificate test: `det T = ± 1` and `Q * Δ_j < Δ_{j+1}` for the leading principal minors
of the Gram matrix, all determinants being read off from triangular witnesses. -/
def certCheck (n : ℕ) (w a : List ℤ) (Q : ℤ) (T : List (List ℤ)) : Bool :=
  let G := gramList n w a T
  let LT := bareissL n T
  let LG := bareissL n G
  witnessOK n LT T && (dval n LT T n == 1 || dval n LT T n == -1) &&
    witnessOK n LG G && allTo n fun j => decide (Q * dval n LG G j < dval n LG G (j + 1))

theorem certCheck_sound {n : ℕ} {w a : List ℤ} {Q : ℤ} {T : List (List ℤ)}
    (h : certCheck n w a Q T = true) :
    IsCertificate (fun i : Fin n => w.getD i 0) (fun i : Fin n => a.getD i 0) Q (toMat n T) := by
  simp only [certCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, allTo_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  constructor
  · rw [← leadingMinor_self, witnessOK_sound h1 n le_rfl]
    exact h2
  · intro j hj
    rw [certGram_toMat, witnessOK_sound h3 j (by omega), witnessOK_sound h3 (j + 1) (by omega)]
    exact h4 j hj

/-! ### Certificate instances for the primes up to 139 -/

/-- The roundings of `C log p` for the primes up to 139, each with the result of its test.
The enclosures are computed at scale `S = C * 10 ^ 12`, as in `replay.py`. -/
def roundsAll (C fuel : ℕ) : List (ℕ × Bool) :=
  primeList139.map
    (roundOne (C * 10 ^ 12) (10 ^ 12) fuel (logInterval 2 1 (C * 10 ^ 12) fuel))

/-- The weights `w_p` for the primes up to 139. -/
def weightList : List ℤ := primeList139.map fun p => ((weight p : ℕ) : ℤ)

/-- The complete test of one certificate instance: the roundings of `C log p` are certified and
the matrix `T` passes `certCheck` for `Q(L)`. -/
def instanceCheck (C fuel L : ℕ) (T : List (List ℤ)) : Bool :=
  let r := roundsAll C fuel
  r.all (fun x => x.2) && certCheck 34 weightList (r.map fun x => (x.1 : ℤ)) (Qbound L) T

lemma primeList139_length : primeList139.length = 34 := rfl

theorem instanceCheck_sound {C fuel L : ℕ} {T : List (List ℤ)}
    (h : instanceCheck C fuel L T = true) : CertificateInstance C L := by
  simp only [instanceCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hr, hc⟩ := h
  have hcert := certCheck_sound hc
  refine ⟨fun i : Fin 34 => ((roundsAll C fuel).map fun x => (x.1 : ℤ)).getD i 0, toMat 34 T,
    fun i => ?_, ?_⟩
  · have hi : i.val < primeList139.length := by rw [primeList139_length]; exact i.isLt
    have hlh := logInterval_sound (num := 2) (den := 1) (C * 10 ^ 12) fuel one_pos
      (by norm_num) (by norm_num)
    simp only [Nat.cast_one, Real.log_one, sub_zero, Nat.cast_ofNat] at hlh
    have hmem : roundOne (C * 10 ^ 12) (10 ^ 12) fuel (logInterval 2 1 (C * 10 ^ 12) fuel)
        (prime139 i) ∈ roundsAll C fuel := by
      unfold roundsAll prime139
      exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
    have hok := hr _ hmem
    have hval : ((roundsAll C fuel).map fun x => (x.1 : ℤ)).getD i 0 =
        ((roundOne (C * 10 ^ 12) (10 ^ 12) fuel (logInterval 2 1 (C * 10 ^ 12) fuel)
          (prime139 i)).1 : ℤ) := by
      simp [roundsAll, prime139, List.getD_eq_getElem?_getD, hi]
    beta_reduce
    rw [hval]
    exact roundOne_sound (by positivity) hlh hok
  · have hw : (fun i : Fin 34 => weightList.getD i 0) =
        fun i : Fin 34 => ((weight (prime139 i) : ℕ) : ℤ) := by
      funext i
      have hi : i.val < primeList139.length := by rw [primeList139_length]; exact i.isLt
      simp [weightList, prime139, List.getD_eq_getElem?_getD, hi]
    rw [hw] at hcert
    exact hcert

end Smooth139

#print axioms Smooth139.leadingMinor_eq_of_witness
#print axioms Smooth139.certCheck_sound
#print axioms Smooth139.instanceCheck_sound
