/-
OEIS A085640 (offset 1): a(n) = Resultant(x^3 - 1, T_n(x)), T_n the Chebyshev polynomial of
the first kind.

Statements:
* a(n) = (T_n(1 + sqrt 3) + T_n(1 - sqrt 3))/2            (`A085640.formula`);
* a(m) divides a(j*m) for every odd j                       (`A085640.dvd_of_odd`).
Both are proved for all n, m >= 0 (in particular for the entry's range n >= 1).

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

open Polynomial Polynomial.Chebyshev

namespace A085640

/-- The sequence of the entry: the resultant of `x^3 - 1` and `T_n`. -/
noncomputable def a (n : ℕ) : ℤ := resultant (X ^ 3 - 1 : ℤ[X]) (T ℤ (n : ℤ))

/-! ### A product formula for Chebyshev values -/

/-- `t x n = T_n(x)`. -/
noncomputable def t (x : ℂ) (n : ℕ) : ℂ := (T ℂ (n : ℤ)).eval x

theorem t_add_two (x : ℂ) (n : ℕ) : t x (n + 2) = 2 * x * t x (n + 1) - t x n := by
  unfold t
  push_cast
  rw [T_add_two]
  simp

theorem t_zero (x : ℂ) : t x 0 = 1 := by simp [t]

theorem t_one (x : ℂ) : t x 1 = x := by simp [t]

theorem t_two (x : ℂ) : t x 2 = 2 * x ^ 2 - 1 := by
  have h := t_add_two x 0
  simp only [zero_add] at h
  rw [h, t_one, t_zero]; ring

theorem t_three (x : ℂ) : t x 3 = 4 * x ^ 3 - 3 * x := by
  have h : t x 3 = 2 * x * t x 2 - t x 1 := t_add_two x 1
  rw [h, t_two, t_one]; ring

theorem prod_rec (x y : ℂ) (n : ℕ) :
    t x (n + 4) * t y (n + 4) = 4 * x * y * (t x (n + 3) * t y (n + 3))
      - (4 * x ^ 2 + 4 * y ^ 2 - 2) * (t x (n + 2) * t y (n + 2))
      + 4 * x * y * (t x (n + 1) * t y (n + 1)) - t x n * t y n := by
  have a4x : t x (n + 4) = 2 * x * t x (n + 3) - t x (n + 2) := t_add_two x (n + 2)
  have a3x : t x (n + 3) = 2 * x * t x (n + 2) - t x (n + 1) := t_add_two x (n + 1)
  have a2x : t x (n + 2) = 2 * x * t x (n + 1) - t x n := t_add_two x n
  have a4y : t y (n + 4) = 2 * y * t y (n + 3) - t y (n + 2) := t_add_two y (n + 2)
  have a3y : t y (n + 3) = 2 * y * t y (n + 2) - t y (n + 1) := t_add_two y (n + 1)
  have a2y : t y (n + 2) = 2 * y * t y (n + 1) - t y n := t_add_two y n
  rw [a4x, a4y, a3x, a3y, a2x, a2y]
  ring

theorem sum_rec (p q : ℂ) (n : ℕ) :
    t p (n + 4) + t q (n + 4) = 2 * (p + q) * (t p (n + 3) + t q (n + 3))
      - (2 + 4 * (p * q)) * (t p (n + 2) + t q (n + 2))
      + 2 * (p + q) * (t p (n + 1) + t q (n + 1)) - (t p n + t q n) := by
  have a4x : t p (n + 4) = 2 * p * t p (n + 3) - t p (n + 2) := t_add_two p (n + 2)
  have a3x : t p (n + 3) = 2 * p * t p (n + 2) - t p (n + 1) := t_add_two p (n + 1)
  have a2x : t p (n + 2) = 2 * p * t p (n + 1) - t p n := t_add_two p n
  have a4y : t q (n + 4) = 2 * q * t q (n + 3) - t q (n + 2) := t_add_two q (n + 2)
  have a3y : t q (n + 3) = 2 * q * t q (n + 2) - t q (n + 1) := t_add_two q (n + 1)
  have a2y : t q (n + 2) = 2 * q * t q (n + 1) - t q n := t_add_two q n
  rw [a4x, a4y, a3x, a3y, a2x, a2y]
  ring

/-- If `p + q = 2xy` and `pq = x^2 + y^2 - 1` then `2 T_n(x) T_n(y) = T_n(p) + T_n(q)`. -/
theorem two_mul_prod (x y p q : ℂ) (hs : p + q = 2 * (x * y)) (hp : p * q = x ^ 2 + y ^ 2 - 1)
    (n : ℕ) : 2 * (t x n * t y n) = t p n + t q n := by
  have key : ∀ n, (2 * (t x n * t y n) = t p n + t q n) ∧
      (2 * (t x (n + 1) * t y (n + 1)) = t p (n + 1) + t q (n + 1)) ∧
      (2 * (t x (n + 2) * t y (n + 2)) = t p (n + 2) + t q (n + 2)) ∧
      (2 * (t x (n + 3) * t y (n + 3)) = t p (n + 3) + t q (n + 3)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [t_zero, t_zero, t_zero, t_zero]; norm_num
      · simp only [zero_add]
        rw [t_one, t_one, t_one, t_one]; exact hs.symm
      · simp only [zero_add]
        rw [t_two, t_two, t_two, t_two]
        linear_combination (-2) * (p + q + 2 * (x * y)) * hs + 4 * hp
      · simp only [zero_add]
        rw [t_three, t_three, t_three, t_three]
        linear_combination (-4 * ((p + q) ^ 2 + (p + q) * (2 * x * y) + (2 * x * y) ^ 2)
          + 12 * (p * q) + 3) * hs + 12 * (2 * x * y) * hp
    | succ n ih =>
      obtain ⟨i0, i1, i2, i3⟩ := ih
      refine ⟨i1, i2, i3, ?_⟩
      have hW := prod_rec x y n
      have hS := sum_rec p q n
      have e : n + 1 + 3 = n + 4 := by ring
      rw [e]
      linear_combination 2 * hW - hS + 4 * x * y * i3 - (4 * x ^ 2 + 4 * y ^ 2 - 2) * i2
        + 4 * x * y * i1 - i0 - 2 * (t p (n + 3) + t q (n + 3)) * hs
        + 4 * (t p (n + 2) + t q (n + 2)) * hp - 2 * (t p (n + 1) + t q (n + 1)) * hs
  exact (key n).1

/-! ### The cube roots of unity and the resultant -/

/-- A primitive cube root of unity. -/
noncomputable def w : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

theorem hw : w ^ 2 + w + 1 = 0 := by
  unfold w
  linear_combination (Complex.I ^ 2 / 4) * sqrt3_sq + (3 / 4 : ℂ) * Complex.I_sq

theorem hCw : (C w : ℂ[X]) ^ 2 + C w + 1 = 0 := by
  have h := congrArg (fun z : ℂ => (Polynomial.C z : ℂ[X])) hw
  simpa using h

theorem res_quad (g : ℂ[X]) :
    resultant (X ^ 2 + X + 1 : ℂ[X]) g = eval w g * eval (w ^ 2) g := by
  have hfac : (X ^ 2 + X + 1 : ℂ[X]) = (X - C w) * (X - C (w ^ 2)) := by
    have e : (C (w ^ 2) : ℂ[X]) = C w ^ 2 := map_pow Polynomial.C w 2
    rw [e]
    linear_combination (X - C w + 1) * hCw
  have hne2 : (X - C w) ≠ 0 := X_sub_C_ne_zero _
  have hne3 : (X - C (w ^ 2)) ≠ 0 := X_sub_C_ne_zero _
  have hd2 : ((X - C w) * (X - C (w ^ 2))).natDegree = 1 + 1 := by
    rw [natDegree_mul hne2 hne3, natDegree_X_sub_C, natDegree_X_sub_C]
  have h2 := resultant_mul_left (X - C w) (X - C (w ^ 2)) g g.natDegree le_rfl
  simp only [natDegree_X_sub_C] at h2
  rw [hfac, hd2, h2, resultant_X_sub_C_left _ _ _ le_rfl, resultant_X_sub_C_left _ _ _ le_rfl]

theorem res_cube (g : ℂ[X]) :
    resultant (X ^ 3 - 1 : ℂ[X]) g = eval 1 g * (eval w g * eval (w ^ 2) g) := by
  have hfac : (X ^ 3 - 1 : ℂ[X]) = (X - C 1) * (X ^ 2 + X + 1) := by
    rw [map_one]; ring
  have hne1 : (X - C (1 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have hd2 : (X ^ 2 + X + 1 : ℂ[X]).natDegree = 2 := by
    have : (X ^ 2 + X + 1 : ℂ[X]) = X ^ 2 + (X + C 1) := by rw [map_one]; ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hne2 : (X ^ 2 + X + 1 : ℂ[X]) ≠ 0 := by
    intro h; rw [h] at hd2; simp at hd2
  have hd : ((X - C (1 : ℂ)) * (X ^ 2 + X + 1)).natDegree = 1 + 2 := by
    rw [natDegree_mul hne1 hne2, natDegree_X_sub_C, hd2]
  have h1 := resultant_mul_left (X - C (1 : ℂ)) (X ^ 2 + X + 1) g g.natDegree le_rfl
  simp only [natDegree_X_sub_C, hd2] at h1
  have h2 := res_quad g
  rw [hd2] at h2
  rw [hfac, hd, h1, resultant_X_sub_C_left _ _ _ le_rfl, h2]

theorem cast_res (f g : ℤ[X]) :
    ((resultant f g : ℤ) : ℂ) =
      resultant (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map]
  rfl

theorem cast_cube (g : ℤ[X]) :
    ((resultant (X ^ 3 - 1 : ℤ[X]) g : ℤ) : ℂ) =
      eval 1 (g.map (Int.castRingHom ℂ)) *
        (eval w (g.map (Int.castRingHom ℂ)) * eval (w ^ 2) (g.map (Int.castRingHom ℂ))) := by
  have hmap : (X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom ℂ) = X ^ 3 - 1 := by simp
  rw [cast_res, hmap, res_cube]

theorem cast_quad (g : ℤ[X]) :
    ((resultant (X ^ 2 + X + 1 : ℤ[X]) g : ℤ) : ℂ) =
      eval w (g.map (Int.castRingHom ℂ)) * eval (w ^ 2) (g.map (Int.castRingHom ℂ)) := by
  have hmap : (X ^ 2 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ) = X ^ 2 + X + 1 := by simp
  rw [cast_res, hmap, res_quad]

/-- `a(n) = T_n(w) * T_n(w^2)` for a primitive cube root of unity `w`. -/
theorem cast_a (n : ℕ) : ((a n : ℤ) : ℂ) = t w n * t (w ^ 2) n := by
  unfold a t
  rw [cast_cube, map_T, T_eval_one, one_mul]

/-- A085640: `a(n) = (T_n(1 + sqrt 3) + T_n(1 - sqrt 3))/2`. -/
theorem formula (n : ℕ) :
    ((a n : ℤ) : ℝ) =
      ((T ℝ (n : ℤ)).eval (1 + Real.sqrt 3) + (T ℝ (n : ℤ)).eval (1 - Real.sqrt 3)) / 2 := by
  have key : ∀ r : ℝ, (((T ℝ (n : ℤ)).eval r : ℝ) : ℂ) = t (r : ℂ) n := fun r =>
    algebraMap_eval_T (R := ℝ) (R' := ℂ) r n
  have hs : ((1 + Real.sqrt 3 : ℝ) : ℂ) + ((1 - Real.sqrt 3 : ℝ) : ℂ) = 2 * (w * w ^ 2) := by
    push_cast
    linear_combination (-2) * (w - 1) * hw
  have hp : ((1 + Real.sqrt 3 : ℝ) : ℂ) * ((1 - Real.sqrt 3 : ℝ) : ℂ)
      = w ^ 2 + (w ^ 2) ^ 2 - 1 := by
    push_cast
    linear_combination (-1) * sqrt3_sq - (w ^ 2 - w + 1) * hw
  have main := two_mul_prod w (w ^ 2) _ _ hs hp n
  have hC : ((a n : ℤ) : ℂ) =
      ((((T ℝ (n : ℤ)).eval (1 + Real.sqrt 3) + (T ℝ (n : ℤ)).eval (1 - Real.sqrt 3)) / 2 : ℝ)
        : ℂ) := by
    rw [cast_a, Complex.ofReal_div, Complex.ofReal_add, key, key, Complex.ofReal_ofNat]
    linear_combination (1 / 2 : ℂ) * main
  exact_mod_cast hC

/-- A085640: `a(m)` divides `a(j*m)` for odd `j`. -/
theorem dvd_of_odd (m j : ℕ) (hj : Odd j) : a m ∣ a (j * m) := by
  obtain ⟨Q, hQ⟩ : (X : ℤ[X]) ∣ T ℤ (j : ℤ) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact T_eval_zero_of_odd ℤ (by exact_mod_cast hj)
  set G : ℤ[X] := Q.comp (T ℤ (m : ℤ)) with hG
  have hT : T ℤ ((j * m : ℕ) : ℤ) = T ℤ (m : ℤ) * G := by
    push_cast
    rw [T_mul, hQ, mul_comp, X_comp]
  have hTc : T ℂ ((j * m : ℕ) : ℤ) = T ℂ (m : ℤ) * G.map (Int.castRingHom ℂ) := by
    rw [← map_T (Int.castRingHom ℂ), hT, Polynomial.map_mul, map_T]
  refine Dvd.intro (resultant (X ^ 2 + X + 1 : ℤ[X]) G) ?_
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, cast_a, cast_a, cast_quad]
  unfold t
  rw [hTc, eval_mul, eval_mul]
  ring

end A085640

#print axioms A085640.formula
#print axioms A085640.dvd_of_odd
