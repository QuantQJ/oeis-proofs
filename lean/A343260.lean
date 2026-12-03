import Mathlib

/-! A343260: a(n) = 2 T_n((n+1)/2) = V_n(n+1), where V_0 = 2, V_1 = P, V_(n+2) = P V_(n+1) - V_n.
    Theorem: n^2 divides V_n(n+1) - V_n(1), and V_n(1) = 2, 1, -1, -2, -1, 1 (period 6) = 2 cos(n Pi/3).
    In particular a(n) = 1 (mod n^2) when gcd(n, 6) = 1 (conjecture of Peter Bala for prime powers p^r, p >= 5). -/

namespace A343260
open Polynomial

/-- the Lucas sequence V_n(P, 1) as integers -/
def V : ℕ → ℤ → ℤ
  | 0, _ => 2
  | 1, P => P
  | n + 2, P => P * V (n + 1) P - V n P

noncomputable def Vp : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * Vp (n + 1) - Vp n

noncomputable def Up : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => X * Up (n + 1) - Up n

theorem Up_succ_succ (n : ℕ) : Up (n + 2) = X * Up (n + 1) - Up n := by rw [Up]
theorem Vp_succ_succ (n : ℕ) : Vp (n + 2) = X * Vp (n + 1) - Vp n := by rw [Vp]

theorem eval_Vp : ∀ (n : ℕ) (P : ℤ), (Vp n).eval P = V n P
  | 0, P => by simp [Vp, V]
  | 1, P => by simp [Vp, V]
  | n + 2, P => by rw [Vp_succ_succ, V, eval_sub, eval_mul, eval_X, eval_Vp (n + 1) P, eval_Vp n P]

theorem V_eq : ∀ n : ℕ, Vp n = 2 * Up (n + 1) - X * Up n
  | 0 => by simp [Vp, Up]
  | 1 => by
      have h : Up 2 = X * Up 1 - Up 0 := Up_succ_succ 0
      rw [h]; simp [Vp, Up]; ring
  | n + 2 => by
      have h3 : Up (n + 2 + 1) = X * Up (n + 2) - Up (n + 1) := Up_succ_succ (n + 1)
      rw [Vp_succ_succ, V_eq (n + 1), V_eq n, h3, Up_succ_succ n]; ring

theorem dV : ∀ n : ℕ, derivative (Vp n) = (n : ℤ[X]) * Up n
  | 0 => by simp [Vp, Up]
  | 1 => by simp [Vp, Up]
  | n + 2 => by
      have h1 := V_eq (n + 1)
      rw [Up_succ_succ n] at h1
      rw [Vp_succ_succ, derivative_sub, derivative_mul, derivative_X, dV (n + 1), dV n, Up_succ_succ n, h1]
      push_cast; ring

/-- n² ∣ V_n(n+1) − V_n(1) -/
theorem main (n : ℕ) : ((n : ℤ) ^ 2) ∣ V n (n + 1) - V n 1 := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (Vp n) (1 : ℤ) (n : ℤ)
  have h : V n (n + 1) = (Vp n).eval (1 + (n : ℤ)) := by rw [eval_Vp]; ring_nf
  rw [h, hk, dV, ← eval_Vp n 1]
  refine ⟨(Up n).eval 1 + k, ?_⟩
  simp only [eval_mul, eval_natCast]
  ring

theorem V_one_three (n : ℕ) : V (n + 3) 1 = - V n 1 := by
  have h1 : V (n + 3) 1 = 1 * V (n + 2) 1 - V (n + 1) 1 := by rw [V]
  have h2 : V (n + 2) 1 = 1 * V (n + 1) 1 - V n 1 := by rw [V]
  rw [h1, h2]; ring
theorem V_one_six (n : ℕ) : V (n + 6) 1 = V n 1 := by
  rw [show n + 6 = (n + 3) + 3 by ring, V_one_three, V_one_three]; ring
theorem V_one_values : V 0 1 = 2 ∧ V 1 1 = 1 ∧ V 2 1 = -1 ∧ V 3 1 = -2 ∧ V 4 1 = -1 ∧ V 5 1 = 1 := by decide

/-- sanity: the first terms of A343260 (offset 0): 2, 2, 7, 52, 527, 6726 -/
theorem data : V 0 1 = 2 ∧ V 1 2 = 2 ∧ V 2 3 = 7 ∧ V 3 4 = 52 ∧ V 4 5 = 527 ∧ V 5 6 = 6726 := by decide

end A343260

#print axioms A343260.main
#print axioms A343260.V_one_six
