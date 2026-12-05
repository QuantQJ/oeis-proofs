/-
Shared definitions and lemmas for the entries A191107, A003278, A055246, A190640
(and the general lemma on "the n-th number such that ...").

All four sequences are defined here from the wording of their OEIS entries, and each is
shown to be an affine image of the map T that reads the binary digits of m in base 3.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace C2

/-- If `f` is strictly increasing and its values are exactly the numbers satisfying `p`,
then `f n` is the `n`-th (counting from 0) number satisfying `p`. -/
theorem nth_eq_of_strictMono {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hp : ∀ x, p x ↔ ∃ m, f m = x) (n : ℕ) : Nat.nth p n = f n := by
  have hrange : Set.range f = {x | p x} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact (hp x).symm
  have hinf : {x | p x}.Infinite := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hf.injective
  have h1 : Set.range (Nat.nth p) = Set.range f := by
    rw [hrange]
    exact Nat.range_nth_of_infinite hinf
  have h2 : Nat.nth p = f :=
    Set.range_injOn_strictMono_of_wellFoundedLT (Nat.nth_strictMono hinf) hf h1
  rw [h2]

/-! ## The map "binary digits read in base 3" -/

/-- `T m` is the number whose base-3 digits are the binary digits of `m`. -/
def T (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_bit (m b : ℕ) (hb : b < 2) : T (2 * m + b) = 3 * T m + b := by
  rcases Nat.eq_zero_or_pos (2 * m + b) with h | h
  · have hm : m = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hm hb0
    simp [T]
  · unfold T
    have h1 : (2 * m + b) % 2 = b := by omega
    have h2 : (2 * m + b) / 2 = m := by omega
    rw [Nat.digits_def' (by norm_num) h, Nat.ofDigits_cons, h1, h2]
    ring

theorem T_even (m : ℕ) : T (2 * m) = 3 * T m := by
  have h := T_bit m 0 (by norm_num)
  simpa using h

theorem T_odd (m : ℕ) : T (2 * m + 1) = 3 * T m + 1 := T_bit m 1 (by norm_num)

theorem T_rec (m : ℕ) : T m = 3 * T (m / 2) + m % 2 := by
  have h := T_bit (m / 2) (m % 2) (Nat.mod_lt _ (by norm_num))
  have e : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  rw [e] at h
  exact h

theorem T_lt_succ (m : ℕ) : T m < T (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [T_even, T_odd]
      omega
    · have hk := ih k (by omega)
      have he : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [he, T_odd, T_even]
      omega

theorem T_strictMono : StrictMono T := strictMono_nat_of_lt_succ T_lt_succ

/-- Numbers with no digit 2 in base 3 are exactly the values of `T`. -/
theorem no_two_iff (x : ℕ) : 2 ∉ Nat.digits 3 x ↔ ∃ m, T m = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · constructor
      · intro _
        exact ⟨0, T_zero⟩
      · intro _
        simp
    · rw [Nat.digits_def' (by norm_num) hx, List.mem_cons, not_or, ih (x / 3) (by omega)]
      constructor
      · rintro ⟨h2, m, hm⟩
        refine ⟨2 * m + x % 3, ?_⟩
        rw [T_bit m (x % 3) (by omega), hm]
        omega
      · rintro ⟨m, hm⟩
        have hr := T_rec m
        exact ⟨by omega, m / 2, by omega⟩

/-- Numbers with no digit 1 in base 3 are exactly the values of `2 * T`. -/
theorem no_one_iff (x : ℕ) : 1 ∉ Nat.digits 3 x ↔ ∃ m, 2 * T m = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · constructor
      · intro _
        exact ⟨0, by rw [T_zero]⟩
      · intro _
        simp
    · rw [Nat.digits_def' (by norm_num) hx, List.mem_cons, not_or, ih (x / 3) (by omega)]
      constructor
      · rintro ⟨h1, m, hm⟩
        refine ⟨2 * m + x % 3 / 2, ?_⟩
        rw [T_bit m (x % 3 / 2) (by omega)]
        omega
      · rintro ⟨m, hm⟩
        have hr := T_rec m
        exact ⟨by omega, m / 2, by omega⟩

/-! ## The four sequences, from the entries' own definitions -/

/-- Membership in A191107: "a(1)=1, and if x is in a then 3x-2 and 3x+1 are in a". -/
inductive Gen191107 : ℕ → Prop
  | one : Gen191107 1
  | left {x : ℕ} : Gen191107 x → Gen191107 (3 * x - 2)
  | right {x : ℕ} : Gen191107 x → Gen191107 (3 * x + 1)

/-- A191107 (offset 1): the increasing sequence of the generated numbers. -/
noncomputable def a191107 (n : ℕ) : ℕ := Nat.nth Gen191107 (n - 1)

/-- A003278 (offset 1), first definition in the name: "a(n)-1 in ternary = n-1 in binary". -/
def a003278 (n : ℕ) : ℕ := 1 + Nat.ofDigits 3 (Nat.digits 2 (n - 1))

/-- A190640 (offset 1): "Numbers whose base-3 expansion ends in 2 and does not contain
any 1's", in increasing order. -/
noncomputable def a190640 (n : ℕ) : ℕ :=
  Nat.nth (fun x => 1 ∉ Nat.digits 3 x ∧ x % 3 = 2) (n - 1)

/-- A005836 (offset 1): "Numbers whose base-3 representation contains no 2". -/
noncomputable def a005836 (n : ℕ) : ℕ := Nat.nth (fun x => 2 ∉ Nat.digits 3 x) (n - 1)

/-- Cantor middle-third construction, on integer numerators: after `j` steps the closed
intervals that remain are `[c/3^j, (c+1)/3^j]` for `c` in `cantorKept j` (in increasing order).
One step replaces `[c/3^j, (c+1)/3^j]` by its two outer thirds, whose left numerators over
`3^(j+1)` are `3c` and `3c+2`. -/
def cantorKept : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (cantorKept j).flatMap (fun c => [3 * c, 3 * c + 2])

/-- The open intervals erased at step `k ≥ 1` are the middle thirds
`((3c+1)/3^k, (3c+2)/3^k)` of the intervals kept after `k-1` steps; `cantorErased k` lists
their left numerators in increasing order. -/
def cantorErased (k : ℕ) : List ℕ := (cantorKept (k - 1)).map (fun c => 3 * c + 1)

/-- A055246 (offset 1): `a(n)` is the numerator of the `n`-th interval erased at a step `k`
with `n ≤ 2^(k-1)`.  The step `k = n` is used here; `cantorErased_eq_map_a055246` in
`A055246.lean` shows that every step `k ≥ 1` gives the same values. -/
def a055246 (n : ℕ) : ℕ := (cantorErased n).getD (n - 1) 0

/-! ## Closed forms -/

theorem gen191107_iff (x : ℕ) : Gen191107 x ↔ ∃ m, 3 * T m + 1 = x := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨0, by rw [T_zero]⟩
    | left _ ih =>
      obtain ⟨m, rfl⟩ := ih
      exact ⟨2 * m, by have := T_even m; omega⟩
    | right _ ih =>
      obtain ⟨m, rfl⟩ := ih
      exact ⟨2 * m + 1, by have := T_odd m; omega⟩
  · rintro ⟨m, rfl⟩
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [T_zero]
        exact Gen191107.one
      · have hr := T_rec m
        have hg := ih (m / 2) (by omega)
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · have e : 3 * T m + 1 = 3 * (3 * T (m / 2) + 1) - 2 := by omega
          rw [e]
          exact Gen191107.left hg
        · have e : 3 * T m + 1 = 3 * (3 * T (m / 2) + 1) + 1 := by omega
          rw [e]
          exact Gen191107.right hg

theorem a191107_eq (n : ℕ) : a191107 n = 3 * T (n - 1) + 1 := by
  have hf : StrictMono (fun m => 3 * T m + 1) := by
    intro a b hab
    have h := T_strictMono hab
    show 3 * T a + 1 < 3 * T b + 1
    omega
  exact nth_eq_of_strictMono hf gen191107_iff (n - 1)

theorem a003278_eq (n : ℕ) : a003278 n = T (n - 1) + 1 := by
  unfold a003278 T
  ring

theorem a005836_eq (n : ℕ) : a005836 n = T (n - 1) :=
  nth_eq_of_strictMono T_strictMono no_two_iff (n - 1)

theorem a190640_eq (n : ℕ) : a190640 n = 6 * T (n - 1) + 2 := by
  have hf : StrictMono (fun m => 6 * T m + 2) := by
    intro a b hab
    have h := T_strictMono hab
    show 6 * T a + 2 < 6 * T b + 2
    omega
  refine nth_eq_of_strictMono hf (fun x => ?_) (n - 1)
  rw [no_one_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, h3⟩
    have hr := T_rec m
    refine ⟨m / 2, ?_⟩
    show 6 * T (m / 2) + 2 = x
    omega
  · rintro ⟨m, hm⟩
    have hm' : 6 * T m + 2 = x := hm
    exact ⟨⟨2 * m + 1, by rw [T_odd]; omega⟩, by omega⟩

theorem map_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    (List.range (2 * n)).map f =
      (List.range n).flatMap (fun i => [f (2 * i), f (2 * i + 1)]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, List.range_succ, List.range_succ, List.map_append, List.map_append, ih,
      List.range_succ, List.flatMap_append]
    simp

theorem cantorKept_eq (j : ℕ) : cantorKept j = (List.range (2 ^ j)).map (fun i => 2 * T i) := by
  induction j with
  | zero => simp [cantorKept, T_zero]
  | succ j ih =>
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [cantorKept, ih, e, map_range_two_mul, List.flatMap_map]
    congr 1
    funext i
    rw [T_even, T_odd]
    simp only [List.cons.injEq, and_true]
    constructor <;> ring

theorem cantorErased_eq (k : ℕ) :
    cantorErased k = (List.range (2 ^ (k - 1))).map (fun i => 6 * T i + 1) := by
  rw [cantorErased, cantorKept_eq, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  ring

theorem a055246_eq (n : ℕ) : a055246 n = 6 * T (n - 1) + 1 := by
  have h : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  unfold a055246
  rw [cantorErased_eq]
  simp [List.getD_eq_getElem?_getD, h]

end C2
