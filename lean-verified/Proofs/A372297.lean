/-
OEIS A372297 (offset 1): "Limit of the recursion B(k) = T[k](B(k-1)), where B(1) = (1,2,3,4,5,...)
and T[k] is the transformation that permutes the entries k(2i-1) and k(2i) for all positive
integers i, if k is prime."

Statement: a(n) = n if and only if n = 1, or n is a multiple of 4, n >= 8, and
gpf(n) = lpf((n-2)/2) + 2  (largest prime factor of n, least prime factor of (n-2)/2).

Formalization.
* `B k j` is the entry at position j of B(k) (`B 0 = B 1` is the identity; for prime k the entry
  at position j of B(k) is the entry of B(k-1) at the partner position of j).
* `B_stable`: B(k)(j) = B(j)(j) for all k >= j >= 1, so the limit exists; `a n = B n n`.
* `pos n k` is the position of the label n in B(k)  (`B_pos`).
* `Crit n`: 8 <= n, 4 | n, and there is a prime p > 2 with p + 2 prime, p | n - 2, p + 2 | n,
  no prime r with 2 < r < p divides n - 2, and no prime r > p + 2 divides n.
  For such n, p = lpf((n-2)/2) and p + 2 = gpf(n)  (`Crit.minFac`).
* `a_eq_self_iff`: for n >= 1, a(n) = n if and only if n = 1 or Crit n.
  The direction "only if" (necessity) is `necessity`; "if" is `criterion_sufficient`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A372297

/-- The partner position of `x` at stage `p` (identity unless `p` is prime and divides `x`). -/
def move (p x : ℕ) : ℕ :=
  if p.Prime ∧ p ∣ x then
    if (x / p) % 2 = 1 then x + p else x - p
  else x

/-- The position of a label after stage `k`. -/
def pos (label : ℕ) : ℕ → ℕ
  | 0 => label
  | k + 1 => move (k + 1) (pos label k)

/-- The sequence `B(k)`: entry at position `j`. -/
def B : ℕ → ℕ → ℕ
  | 0, j => j
  | k + 1, j => B k (move (k + 1) j)

/-- The limit sequence of the entry. -/
def a (n : ℕ) : ℕ := B n n

/-! ### `B`, `pos` and the limit -/

theorem move_mul {p : ℕ} (hp : p.Prime) (c : ℕ) :
    move p (p * c) = if c % 2 = 1 then p * c + p else p * c - p := by
  unfold move
  rw [if_pos ⟨hp, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hp.pos]

theorem move_move (p x : ℕ) : move p (move p x) = x := by
  by_cases h : p.Prime ∧ p ∣ x
  · obtain ⟨hp, c, rfl⟩ := h
    rw [move_mul hp]
    split_ifs with hc
    · have e : p * c + p = p * (c + 1) := by ring
      rw [e, move_mul hp, if_neg (by omega)]
      simp [Nat.mul_succ]
    · rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp [move]
      · have e : p * c - p = p * (c - 1) := by rw [Nat.mul_sub_one]
        rw [e, move_mul hp, if_pos (by omega), ← Nat.mul_succ]
        congr 1
        omega
  · have e : move p x = x := by unfold move; rw [if_neg h]
    rw [e, e]

theorem B_pos (n k : ℕ) : B k (pos n k) = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show B k (move (k + 1) (move (k + 1) (pos n k))) = n
    rw [move_move]; exact ih

theorem B_injective (k : ℕ) : Function.Injective (B k) := by
  induction k with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    have h' : move (k + 1) x = move (k + 1) y := ih h
    have := congrArg (move (k + 1)) h'
    rwa [move_move, move_move] at this

/-- The entry at position `j ≥ 1` no longer changes after stage `j`. -/
theorem B_stable (j k : ℕ) (hj : 0 < j) (hk : j ≤ k) : B k j = B j j := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    show B k (move (k + 1) j) = B j j
    have h : ¬((k + 1).Prime ∧ k + 1 ∣ j) := fun h => by
      have := Nat.le_of_dvd hj h.2
      omega
    have e : move (k + 1) j = j := by unfold move; rw [if_neg h]
    rw [e, ih]

theorem a_eq_self_iff_pos (n : ℕ) (hn : 0 < n) :
    a n = n ↔ ∃ S, ∀ s ≥ S, pos n s = n := by
  constructor
  · intro h
    refine ⟨n, fun s hs => ?_⟩
    apply B_injective s
    rw [B_pos, B_stable n s hn hs]
    exact h.symm
  · rintro ⟨S, hS⟩
    have h1 := B_pos n (max S n)
    rw [hS _ (le_max_left _ _), B_stable n _ hn (le_max_right _ _)] at h1
    exact h1

/-! ### Following one label -/

theorem unchanged {n r s : ℕ} (hrs : r ≤ s)
    (idle : ∀ p, r < p → p ≤ s → p.Prime → ¬ p ∣ pos n r) :
    pos n s = pos n r := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have hk : pos n k = pos n r := ih (fun p hp hpk => idle p hp (by omega))
    have h : ¬((k + 1).Prime ∧ k + 1 ∣ pos n k) := fun h =>
      idle _ (by omega) (by omega) h.1 (hk ▸ h.2)
    show move (k + 1) (pos n k) = pos n r
    unfold move
    rw [if_neg h, hk]

theorem mod2quot {k d : ℕ} (hd : d ∣ k) (h : d % 2 = 1) : (k / d) % 2 = k % 2 := by
  obtain ⟨c, rfl⟩ := hd
  have hd0 : 0 < d := by omega
  rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_mod, h, one_mul, Nat.mod_mod]

theorem pos_pred_step (n r : ℕ) (hr : 0 < r) : pos n r = move r (pos n (r - 1)) := by
  cases r with
  | zero => omega
  | succ k => rfl

theorem pos_two (n : ℕ) :
    pos n 2 = if n % 2 = 1 then n else if n % 4 = 2 then n + 2 else n - 2 := by
  have h1 : pos n 1 = n := by
    show move 1 n = n
    unfold move; rw [if_neg (fun h => Nat.not_prime_one h.1)]
  show move 2 (pos n 1) = _
  rw [h1]; unfold move
  by_cases ho : n % 2 = 1
  · rw [if_neg (fun h => by have := h.2; omega), if_pos ho]
  · rw [if_pos ⟨Nat.prime_two, by omega⟩, if_neg ho]
    by_cases h4 : n % 4 = 2
    · rw [if_pos (by omega), if_pos h4]
    · rw [if_neg (by omega), if_neg h4]

/-- One stage `s + 1 ≥ 3`: no move, a move up from an odd position, or a move down from an
even position. -/
theorem step (n s : ℕ) (hs : 2 ≤ s) :
    (¬((s + 1).Prime ∧ s + 1 ∣ pos n s) ∧ pos n (s + 1) = pos n s) ∨
    ((s + 1).Prime ∧ s + 1 ∣ pos n s ∧ (s + 1) % 2 = 1 ∧ pos n s % 2 = 1 ∧
      pos n (s + 1) = pos n s + (s + 1)) ∨
    ((s + 1).Prime ∧ s + 1 ∣ pos n s ∧ (s + 1) % 2 = 1 ∧ pos n s % 2 = 0 ∧
      pos n (s + 1) = pos n s - (s + 1) ∧ (pos n s = 0 ∨ s + 1 ≤ pos n s)) := by
  by_cases h : (s + 1).Prime ∧ s + 1 ∣ pos n s
  · have hodd : (s + 1) % 2 = 1 := by
      rcases h.1.eq_two_or_odd with h2 | h2 <;> omega
    have hq := mod2quot h.2 hodd
    rcases Nat.mod_two_eq_zero_or_one (pos n s) with he | ho
    · right; right
      refine ⟨h.1, h.2, hodd, he, ?_, ?_⟩
      · show move (s + 1) (pos n s) = _
        unfold move
        rw [if_pos h, if_neg (by rw [hq, he]; decide)]
      · rcases Nat.eq_zero_or_pos (pos n s) with h0 | hpos
        · left; exact h0
        · right; exact Nat.le_of_dvd hpos h.2
    · right; left
      refine ⟨h.1, h.2, hodd, ho, ?_⟩
      show move (s + 1) (pos n s) = _
      unfold move
      rw [if_pos h, if_pos (by rw [hq, ho])]
  · left
    refine ⟨h, ?_⟩
    show move (s + 1) (pos n s) = _
    unfold move
    rw [if_neg h]

/-- An odd label greater than 1 never returns. -/
theorem odd_not_fixed (n : ℕ) (h1 : 1 < n) (ho : n % 2 = 1) (s : ℕ) (hs : n.minFac ≤ s) :
    pos n s ≠ n := by
  have hr := Nat.minFac_prime (show n ≠ 1 by omega)
  have hrd := Nat.minFac_dvd n
  have hr2 : n.minFac % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · exfalso; rw [h] at hrd; omega
    · exact h
  have hr3 : 3 ≤ n.minFac := by have := hr.two_le; omega
  have hprev : pos n (n.minFac - 1) = n := by
    refine unchanged (n := n) (r := 0) (Nat.zero_le _) ?_
    intro p _ hp hprime hd
    have hd' : p ∣ n := hd
    have : n.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hd'
    omega
  have hstart : pos n n.minFac = n + n.minFac := by
    rw [pos_pred_step n _ (by omega), hprev]
    unfold move
    rw [if_pos ⟨hr, hrd⟩, if_pos (by rw [mod2quot hrd hr2]; exact ho)]
  have inv : ∀ s, n.minFac ≤ s →
      (pos n s % 2 = 1 ∧ pos n s < n) ∨ (pos n s % 2 = 0 ∧ pos n s ≤ n + s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => right; rw [hstart]; omega
    | succ s hs ih =>
      rcases step n s (by omega) with ⟨_, e⟩ | ⟨_, _, hodd, hpar, e⟩ | ⟨_, _, hodd, hpar, e, hz⟩
      · rw [e]; omega
      · rw [e]; omega
      · rw [e]; omega
  rcases inv s hs with h | h <;> omega

/-- A label `n ≡ 2 (mod 4)` never returns. -/
theorem two_mod_four_not_fixed (n : ℕ) (h : n % 4 = 2) (s : ℕ) (hs : 2 ≤ s) : pos n s ≠ n := by
  have h2 : pos n 2 = n + 2 := by rw [pos_two, if_neg (by omega), if_pos h]
  have inv : ∀ s, 2 ≤ s →
      (pos n s % 2 = 0 ∧ n + 2 ≤ pos n s) ∨ (pos n s % 2 = 1 ∧ n + 2 ≤ pos n s + s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => left; rw [h2]; omega
    | succ s hs ih =>
      rcases step n s hs with ⟨_, e⟩ | ⟨_, _, hodd, hpar, e⟩ | ⟨_, _, hodd, hpar, e, hz⟩
      · rw [e]; omega
      · rw [e]; omega
      · rw [e]; omega
  rcases inv s hs with h' | h' <;> omega

/-- The criterion. -/
def Crit (n : ℕ) : Prop :=
  8 ≤ n ∧ 4 ∣ n ∧ ∃ p, p.Prime ∧ 2 < p ∧ (p + 2).Prime ∧ p ∣ n - 2 ∧ p + 2 ∣ n ∧
    (∀ r, 2 < r → r < p → r.Prime → ¬ r ∣ n - 2) ∧ (∀ r, p + 2 < r → r.Prime → ¬ r ∣ n)

/-- A label `n ≡ 0 (mod 4)` that returns for good satisfies the criterion. -/
theorem zero_mod_four (n : ℕ) (h4 : n % 4 = 0) (hn : 0 < n) (S : ℕ)
    (hS : ∀ s ≥ S, pos n s = n) : Crit n := by
  have h2 : pos n 2 = n - 2 := by rw [pos_two, if_neg (by omega), if_neg (by omega)]
  have hex : ∃ r, r.Prime ∧ 2 < r ∧ r ∣ n - 2 := by
    by_contra hne
    have := unchanged (n := n) (r := 2) (s := max S 2) (le_max_right _ _) (by
      intro p hp _ hprime hd
      rw [h2] at hd
      exact hne ⟨p, hprime, hp, hd⟩)
    rw [hS _ (le_max_left _ _), h2] at this
    omega
  obtain ⟨p, ⟨hp, hp2, hpd⟩, hmin⟩ : ∃ p, (p.Prime ∧ 2 < p ∧ p ∣ n - 2) ∧
      ∀ r < p, ¬(r.Prime ∧ 2 < r ∧ r ∣ n - 2) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hple : p ≤ n - 2 := Nat.le_of_dvd (by omega) hpd
  have hprev : pos n (p - 1) = n - 2 := by
    refine (unchanged (r := 2) (by omega) ?_).trans h2
    intro r hr hk hprime hd
    rw [h2] at hd
    exact hmin r (by omega) ⟨hprime, hr, hd⟩
  have hstart : pos n p = n - 2 - p := by
    rw [pos_pred_step n p (by omega), hprev]
    unfold move
    rw [if_pos ⟨hp, hpd⟩, if_neg (by rw [mod2quot hpd hpo]; omega)]
  have inv : ∀ s, p ≤ s →
      pos n s = n - 2 - p ∨
      (pos n s = n ∧ (p + 2).Prime ∧ p + 2 ≤ s ∧ p + 2 ∣ n ∧
        ∀ r, r.Prime → p + 2 < r → r ≤ s → ¬ r ∣ n) ∨
      ((pos n s % 2 = 0 ∧ n + 2 ≤ pos n s) ∨ (pos n s % 2 = 1 ∧ n ≤ pos n s + s)) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => left; exact hstart
    | succ s hs ih =>
      rcases ih with i1 | ⟨i2, hq, hqs, hqd, hall⟩ | i3
      · rcases step n s (by omega) with ⟨_, e⟩ | ⟨hpr, hdv, hodd, _, e⟩ | ⟨_, _, _, hpar, _, _⟩
        · left; rw [e]; exact i1
        · by_cases hq : s + 1 = p + 2
          · right; left
            refine ⟨by rw [e, i1]; omega, hq ▸ hpr, by omega, ?_, by intro r _ h1 h2; omega⟩
            have hd' : p + 2 ∣ n - 2 - p := by rw [← hq, ← i1]; exact hdv
            have hn' : (n - 2 - p) + (p + 2) = n := by omega
            rw [← hn']
            exact dvd_add hd' (dvd_refl _)
          · right; right; left
            rw [e, i1]; omega
        · exfalso; rw [i1] at hpar; omega
      · rcases step n s (by omega) with ⟨hno, e⟩ | ⟨_, _, _, hpar, _⟩ | ⟨hpr, hdv, hodd, hpar, e, hz⟩
        · right; left
          refine ⟨by rw [e, i2], hq, by omega, hqd, ?_⟩
          intro r hr h1 h2 hd
          rcases Nat.lt_or_ge r (s + 1) with h | h
          · exact hall r hr h1 (by omega) hd
          · have hrs : r = s + 1 := by omega
            rw [hrs] at hr hd
            exact hno ⟨hr, by rw [i2]; exact hd⟩
        · exfalso; rw [i2] at hpar; omega
        · right; right; right
          rw [i2] at hz
          rw [e, i2]; omega
      · right; right
        rcases step n s (by omega) with ⟨_, e⟩ | ⟨_, _, hodd, hpar, e⟩ | ⟨_, _, hodd, hpar, e, hz⟩
        · rw [e]; omega
        · rw [e]; omega
        · rw [e]; omega
  have hS2 : ∀ s, S ≤ s → p ≤ s →
      (p + 2).Prime ∧ p + 2 ∣ n ∧ ∀ r, r.Prime → p + 2 < r → r ≤ s → ¬ r ∣ n := by
    intro s hs1 hs2
    have hx := hS s hs1
    rcases inv s hs2 with i1 | ⟨_, hq, _, hqd, hall⟩ | i3
    · exfalso; rw [hx] at i1; omega
    · exact ⟨hq, hqd, hall⟩
    · exfalso; rw [hx] at i3; omega
  obtain ⟨hq, hqd, _⟩ := hS2 (max S p) (le_max_left _ _) (le_max_right _ _)
  refine ⟨by omega, Nat.dvd_of_mod_eq_zero h4, p, hp, hp2, hq, hpd, hqd, ?_, ?_⟩
  · intro r hr2 hlt hr hd
    exact hmin r hlt ⟨hr, hr2, hd⟩
  · intro r hlt hr hd
    exact (hS2 (max (max S p) r) (le_trans (le_max_left S p) (le_max_left _ r))
      (le_trans (le_max_right S p) (le_max_left _ r))).2.2 r hr hlt (le_max_right _ _) hd

/-- Necessity: a label `n > 1` that ends at position `n` satisfies the criterion. -/
theorem necessity (n : ℕ) (hn : 0 < n) (h1 : n ≠ 1) (hfix : ∃ S, ∀ s ≥ S, pos n s = n) :
    Crit n := by
  obtain ⟨S, hS⟩ := hfix
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · by_cases h4 : n % 4 = 0
    · exact zero_mod_four n h4 hn S hS
    · exfalso
      exact two_mod_four_not_fixed n (by omega) (max S 2) (le_max_right _ _)
        (hS _ (le_max_left _ _))
  · exfalso
    exact odd_not_fixed n (by omega) ho (max S n.minFac) (le_max_right _ _)
      (hS _ (le_max_left _ _))

/-! ### Sufficiency -/

theorem criterion_sufficient (n p s : ℕ) (hn : 8 ≤ n) (h4 : 4 ∣ n)
    (hp : p.Prime) (hpo : 2 < p) (hq : (p + 2).Prime) (hpdiv : p ∣ n - 2)
    (hqdiv : p + 2 ∣ n)
    (first : ∀ r, 2 < r → r < p → r.Prime → ¬ r ∣ n - 2)
    (last : ∀ r, p + 2 < r → r.Prime → ¬ r ∣ n) (hs : p + 2 ≤ s) :
    pos n s = n := by
  have hpo2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo2 : (p + 2) % 2 = 1 := by omega
  have hp_le := Nat.le_of_dvd (show 0 < n - 2 by omega) hpdiv
  have hq_le := Nat.le_of_dvd (show 0 < n by omega) hqdiv
  have h2 : pos n 2 = n - 2 := by rw [pos_two, if_neg (by omega), if_neg (by omega)]
  have hp0 : pos n (p - 1) = n - 2 := by
    refine (unchanged (r := 2) (by omega) ?_).trans h2
    intro r hr hk hprime
    rw [h2]
    exact first r hr (by omega) hprime
  have hp1 : pos n p = n - (p + 2) := by
    rw [pos_pred_step n p (by omega), hp0]
    unfold move
    rw [if_pos ⟨hp, hpdiv⟩, if_neg (by rw [mod2quot hpdiv hpo2]; omega)]
    omega
  have hpnext : pos n (p + 1) = n - (p + 2) := by
    have hcomp : ¬((p + 1).Prime ∧ p + 1 ∣ pos n p) := by
      intro h
      have hor := h.1.eq_two_or_odd
      omega
    show move (p + 1) (pos n p) = _
    unfold move
    rw [if_neg hcomp, hp1]
  have hdq : p + 2 ∣ n - (p + 2) := Nat.dvd_sub hqdiv (dvd_refl _)
  have hfinal : pos n (p + 2) = n := by
    show move (p + 2) (pos n (p + 1)) = n
    rw [hpnext]
    unfold move
    rw [if_pos ⟨hq, hdq⟩, if_pos (by rw [mod2quot hdq hqo2]; omega)]
    omega
  refine (unchanged hs ?_).trans hfinal
  intro r h _ hprime
  rw [hfinal]
  exact last r h hprime

theorem one_fixed (s : ℕ) : pos 1 s = 1 := by
  refine unchanged (n := 1) (r := 0) (Nat.zero_le _) ?_
  intro p _ _ hprime hd
  have hd' : p ∣ 1 := hd
  have := Nat.le_of_dvd Nat.one_pos hd'
  have := hprime.two_le
  omega

/-- A372297: for `n ≥ 1`, `a(n) = n` if and only if `n = 1` or `n` satisfies the criterion. -/
theorem a_eq_self_iff (n : ℕ) (hn : 0 < n) : a n = n ↔ n = 1 ∨ Crit n := by
  rw [a_eq_self_iff_pos n hn]
  constructor
  · intro h
    by_cases h1 : n = 1
    · left; exact h1
    · right; exact necessity n hn h1 h
  · rintro (rfl | ⟨hn8, h4, p, hp, hp2, hq, hpd, hqd, first, last⟩)
    · exact ⟨0, fun s _ => one_fixed s⟩
    · exact ⟨p + 2, fun s hs => criterion_sufficient n p s hn8 h4 hp hp2 hq hpd hqd first last hs⟩

/-- In the criterion, `p` is the least prime factor of `(n-2)/2` and `p + 2` is the largest
prime factor of `n`. -/
theorem Crit.minFac {n : ℕ} (h : Crit n) :
    4 ∣ n ∧ 8 ≤ n ∧ (((n - 2) / 2).minFac + 2).Prime ∧ ((n - 2) / 2).minFac + 2 ∣ n ∧
      ∀ r, r.Prime → r ∣ n → r ≤ ((n - 2) / 2).minFac + 2 := by
  obtain ⟨hn8, h4, p, hp, hp2, hq, hpd, hqd, first, last⟩ := h
  have hm : n - 2 = 2 * ((n - 2) / 2) := by omega
  have hmodd : ((n - 2) / 2) % 2 = 1 := by omega
  have hpm : p ∣ (n - 2) / 2 := by
    rw [hm] at hpd
    rcases hp.dvd_mul.mp hpd with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · exact h
  have hm1 : (n - 2) / 2 ≠ 1 := by
    intro h1
    rw [h1] at hpm
    have := Nat.le_of_dvd Nat.one_pos hpm
    omega
  have hr := Nat.minFac_prime hm1
  have hrd : ((n - 2) / 2).minFac ∣ n - 2 := by
    exact dvd_trans (Nat.minFac_dvd _) ⟨2, by omega⟩
  have hle : ((n - 2) / 2).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  have hr2 : 2 < ((n - 2) / 2).minFac := by
    rcases hr.eq_two_or_odd with h | h
    · exfalso
      have := Nat.minFac_dvd ((n - 2) / 2)
      rw [h] at this
      omega
    · have := hr.two_le
      omega
  have heq : ((n - 2) / 2).minFac = p := by
    by_contra hne
    exact first _ hr2 (by omega) hr hrd
  rw [heq]
  refine ⟨h4, hn8, hq, hqd, ?_⟩
  intro r hr' hd
  by_contra hlt
  exact last r (by omega) hr' hd

end A372297

#print axioms A372297.B_stable
#print axioms A372297.necessity
#print axioms A372297.a_eq_self_iff
#print axioms A372297.Crit.minFac
