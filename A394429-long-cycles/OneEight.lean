import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq

/-! Modular certificates for the single-8 itinerary of the decimal map A394429.
The final theorems certify first return under decimal digit deletion.
The binary evaluator lets the kernel verify very large exponents directly. -/
namespace OneEight

def modulus (j : ℕ) : ℕ := 9 * 8 ^ j - 5 ^ (j + 1)

private def residue (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => (10 ^ d * residue m ds ^ 2) % m

private theorem residue_spec (m : ℕ) (ds : List ℕ) :
    residue m ds ≡ 10 ^ (Nat.ofDigits 2 ds) [MOD m] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, pow_add, Nat.mul_comm 2 _, pow_mul]
    exact (Nat.mod_modEq _ m).trans ((ih.pow 2).mul_left _)

private theorem certify (j e : ℕ)
    (h : 5 * residue (modulus j) (Nat.digits 2 e) ≡ 24 [MOD modulus j]) :
    5 * 10 ^ e ≡ 24 [MOD modulus j] := by
  have he := residue_spec (modulus j) (Nat.digits 2 e)
  rw [Nat.ofDigits_digits] at he
  exact (he.symm.mul_left 5).trans h

set_option maxRecDepth 8192

theorem period14_congruence : 5 * 10 ^ 1459519839729 ≡ 24 [MOD modulus 13] := by
  apply certify
  decide +kernel

theorem period17_congruence : 5 * 10 ^ 64644673759146 ≡ 24 [MOD modulus 16] := by
  apply certify
  decide +kernel

theorem period21_congruence : 5 * 10 ^ 3036637970741947726 ≡ 24 [MOD modulus 20] := by
  apply certify
  decide +kernel

theorem period26_congruence : 5 * 10 ^ 325925927230208571855113 ≡ 24 [MOD modulus 25] := by
  apply certify
  decide +kernel

#print axioms period14_congruence
#print axioms period17_congruence
#print axioms period21_congruence
#print axioms period26_congruence

/-- Multiply each end digit by the number left after deleting that digit, then add. -/
def decimalMap (x : ℕ) : ℕ :=
  let place := 10 ^ Nat.log 10 x
  (x / place) * (x % place) + (x % 10) * (x / 10)

def FirstReturn (x m : ℕ) : Prop :=
  0 < m ∧ decimalMap^[m] x = x ∧ ∀ i, 0 < i → i < m → decimalMap^[i] x ≠ x

private abbrev Line := ℕ × ℕ
private def val (p : Line) (t : ℕ) := p.1 + p.2 * t

-- A line encodes a decimal integer for every scale R + M*t.
-- These coefficient tests check digit bounds and the exact affine step.
private def stepTest (s x y : Line) (b : ℕ) : Prop :=
  s.1 ≤ x.1 ∧ s.2 ≤ x.2 ∧ x.1 < 2*s.1 ∧ x.2 ≤ 2*s.2 ∧
  x.1 % 10 = b ∧ x.2 % 10 = 0 ∧
  (10+b)*x.1 = 10*y.1 + 10*s.1 + b*b ∧
  (10+b)*x.2 = 10*y.2 + 10*s.2

private instance (s x y : Line) (b : ℕ) : Decidable (stepTest s x y b) := by
  unfold stepTest
  infer_instance

private theorem step_sound {s x y : Line} {e t b : ℕ}
    (hs : val s t = 10^e) (h : stepTest s x y b) :
    decimalMap (val x t) = val y t ∧ val x t % 10 = b := by
  obtain ⟨l₀,l₁,h₀,h₁,b₀,b₁,c₀,c₁⟩ := h
  have lo : val s t ≤ val x t := Nat.add_le_add l₀ (Nat.mul_le_mul_right t l₁)
  have hi : val x t < 2 * val s t := by
    unfold val
    nlinarith only [h₀, Nat.mul_le_mul_right t h₁]
  have last : val x t % 10 = b := by
    unfold val
    rw [Nat.add_mod, Nat.mul_mod, b₁, zero_mul]
    simpa using b₀
  refine ⟨?_, last⟩
  have lg : Nat.log 10 (val x t) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (hs ▸ lo)
    rw [pow_succ, ← hs]
    omega
  have lead : val x t / val s t = 1 := by
    obtain ⟨T,S⟩ := s
    have pos : 0 < val (T,S) t := by rw [hs]; positivity
    exact (Nat.div_eq_iff pos).2 (by constructor <;> omega)
  have rem : val x t % val s t = val x t - val s t := by
    have hh := Nat.mod_add_div (val x t) (val s t)
    rw [lead, Nat.mul_one] at hh
    omega
  have affine : (10+b)*val x t = 10*val y t + 10*val s t + b*b := by
    unfold val
    nlinarith only [c₀, congrArg (· * t) c₁]
  have decomp := Nat.mod_add_div (val x t) 10
  rw [last] at decomp
  unfold decimalMap
  dsimp only
  rw [lg, ← hs, lead, rem, last, one_mul]
  have sub := Nat.sub_add_cancel lo
  nlinarith only [affine, congrArg (b * ·) decomp, sub]

-- Phase zero is the unique phase ending in eight.
private def digit (i : ℕ) := if i = 0 then 8 else 6

private theorem orbit_sound {m e t : ℕ} {s : Line} {row : ℕ → Line}
    (hm : 0 < m) (hs : val s t = 10^e) (close : row m = row 0)
    (checks : ∀ i : Fin m, stepTest s (row i) (row (i+1 : ℕ)) (digit i)) :
    FirstReturn (val (row 0) t) m := by
  have walk (i : ℕ) (h : i ≤ m) : decimalMap^[i] (val (row 0) t) = val (row i) t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact (step_sound hs (checks ⟨i, by omega⟩)).1
  refine ⟨hm, by rw [walk m le_rfl, close], ?_⟩
  intro i hpos hlt eq
  rw [walk i hlt.le] at eq
  have a := (step_sound hs (checks ⟨0, hm⟩)).2
  have b := (step_sound hs (checks ⟨i, hlt⟩)).2
  simp [digit] at a
  simp [digit, Nat.ne_of_gt hpos] at b
  omega

private def point (j i T : ℕ) :=
  let r := if i = 0 ∨ i = j+1 then j else i-1
  (5*T+18 - 8^r * 5^(j-r) * ((5*T-24) / modulus j)) / 3

private def certificateRow (j R i : ℕ) : Line :=
  let p := point j i R
  (p, point j i (R+10*modulus j) - p)

private theorem from_certificate (j R e : ℕ)
    (hR : 10 ^ e % (10*modulus j) = R)
    (close : certificateRow j R (j+1) = certificateRow j R 0)
    (checks : ∀ i : Fin (j+1),
       stepTest (R,10*modulus j) (certificateRow j R i)
         (certificateRow j R (i+1 : ℕ)) (digit i)) :
    ∃ x, 10^e ≤ x ∧ FirstReturn x (j+1) := by
  let t := 10^e / (10*modulus j)
  have hs : val (R,10*modulus j) t = 10^e := by
    simpa [val, t, ← hR] using Nat.mod_add_div (10^e) (10*modulus j)
  refine ⟨_, ?_, orbit_sound (Nat.zero_lt_succ j) hs close checks⟩
  have h := checks ⟨0, Nat.zero_lt_succ j⟩
  rw [← hs]
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right t h.2.1)

private theorem binary_remainder (m e r : ℕ)
    (h : residue m (Nat.digits 2 e) % m = r) : 10^e % m = r := by
  have hs := residue_spec m (Nat.digits 2 e)
  rw [Nat.ofDigits_digits] at hs
  exact Eq.trans (Eq.symm hs) h

/-- Above every bound there is a starting integer of the asserted least period. -/
def ArbitrarilyLargeStarts (m : ℕ) := ∀ B, ∃ x, B < x ∧ FirstReturn x m

private theorem all_lengths (j R e delta : ℕ) (hd : 0 < delta)
    (first : 10^e % (10*modulus j) = R)
    (again : 10^(e+delta) % (10*modulus j) = R)
    (close : certificateRow j R (j+1) = certificateRow j R 0)
    (checks : ∀ i : Fin (j+1),
       stepTest (R,10*modulus j) (certificateRow j R i)
         (certificateRow j R (i+1 : ℕ)) (digit i)) :
    ArbitrarilyLargeStarts (j+1) := by
  have periodic (n : ℕ) : 10^(e+n*delta) ≡ 10^e [MOD 10*modulus j] := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      have rep : 10^(e+delta) ≡ 10^e [MOD 10*modulus j] := again.trans first.symm
      rw [show e + (n+1)*delta = (e+n*delta)+delta by ring, pow_add]
      exact (ih.mul_right (10^delta)).trans (pow_add 10 e delta ▸ rep)
  intro B
  obtain ⟨x, hx, hp⟩ := from_certificate j R (e+B*delta)
    (Eq.trans (periodic B) first) close checks
  refine ⟨x, lt_of_lt_of_le ?_ hx, hp⟩
  apply lt_of_lt_of_le (Nat.lt_pow_self (n := B) (a := 10) (by decide))
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left B hd
  omega


/-- Arbitrarily large decimal integers have least return time 14. -/
theorem exactPeriod14 : ArbitrarilyLargeStarts 14 := by
  apply all_lengths 13 27673513332460 1459519839729 4941698809366
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod14

/-- Arbitrarily large decimal integers have least return time 17. -/
theorem exactPeriod17 : ArbitrarilyLargeStarts 17 := by
  apply all_lengths 16 22286104288296460 64644673759146 119959625215170
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod17

/-- Arbitrarily large decimal integers have least return time 21. -/
theorem exactPeriod21 : ArbitrarilyLargeStarts 21 := by
  apply all_lengths 20 29052286772049575050 3036637970741947726 5009014960698202580
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod21

/-- Arbitrarily large decimal integers have least return time 26. -/
theorem exactPeriod26 : ArbitrarilyLargeStarts 26 := by
  apply all_lengths 25 3264085407844752677956680 325925927230208571855113 340008896650495070620486
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod26

end OneEight
