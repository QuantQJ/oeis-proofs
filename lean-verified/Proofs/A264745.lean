/-
OEIS A264745: "Rectangular array A read by upward antidiagonals in which the entry in
row n and column k is defined by A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), n,k >= 1."

The entry has the formula line
  "Conjectured g.f. for row n: x*(A000045(2^(n-1)+1) - A000045(2^(n-1)-1)*x)/
   (1 - A001566(n)*x + x^2), n >= 1."
A001566 is "a(0) = 3; thereafter, a(n) = a(n-1)^2 - 2" (offset 0).

Statement proved here: the conjectured g.f. is correct after replacing A001566(n) by
A001566(n-1).  That is, for every n >= 1, with c = A001566(n-1),
  Sum_{k>=1} A(n,k) x^k = x*(F(2^(n-1)+1) - F(2^(n-1)-1)*x)/(1 - c*x + x^2).
Equivalently, for n >= 1:
  A(n,1) = F(2^(n-1)+1),
  A(n,2) = c*A(n,1) - F(2^(n-1)-1),
  A(n,k+2) = c*A(n,k+1) - A(n,k) for k >= 1.
As printed (with A001566(n)) the formula fails already for n = 1; that is also proved.

Definitions used: `A n k = Nat.fib (2^(n-1)*(2*k-1) + 1)` (the name line; `Nat.fib` is
Mathlib's Fibonacci sequence, F(0) = 0, F(1) = 1), and `A001566` by its recurrence.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A264745

open PowerSeries

/-- A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), for n, k >= 1. -/
def A (n k : ℕ) : ℕ := Nat.fib (2 ^ (n - 1) * (2 * k - 1) + 1)

/-- A001566: a(0) = 3; thereafter a(n) = a(n-1)^2 - 2. -/
def A001566 : ℕ → ℤ
  | 0 => 3
  | n + 1 => A001566 n ^ 2 - 2

/-- F(m + 2) = F(m) + F(m + 1) over the integers. -/
theorem fibZ_add_two (m : ℕ) :
    (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by
  exact_mod_cast Nat.fib_add_two

/-- Doubling step: F(m + 2d) + F(m) = A001566(j) * F(m + d) with d = 2^(j+1). -/
theorem fib_step (j : ℕ) : ∀ m : ℕ,
    (Nat.fib (m + 2 * 2 ^ (j + 1)) : ℤ) + Nat.fib m
      = A001566 j * Nat.fib (m + 2 ^ (j + 1)) := by
  induction j with
  | zero =>
    intro m
    have h2 := fibZ_add_two m
    have h3 := fibZ_add_two (m + 1)
    have h4 := fibZ_add_two (m + 2)
    have e : m + 2 * 2 ^ (0 + 1) = m + 2 + 2 := by norm_num
    have e' : m + 2 ^ (0 + 1) = m + 2 := by norm_num
    rw [e, e']
    simp only [A001566]
    have h3' : (Nat.fib (m + 1 + 2) : ℤ) = Nat.fib (m + 1) + Nat.fib (m + 2) := h3
    have h4' : (Nat.fib (m + 2 + 2) : ℤ) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := h4
    linarith
  | succ j ih =>
    intro m
    have e1 : m + 2 * 2 ^ (j + 1 + 1) = (m + 2 * 2 ^ (j + 1)) + 2 * 2 ^ (j + 1) := by
      ring
    have e2 : m + 2 ^ (j + 1 + 1) = m + 2 * 2 ^ (j + 1) := by ring
    rw [e1, e2]
    simp only [A001566]
    generalize 2 ^ (j + 1) = d at ih ⊢
    have ha := ih m
    have hb := ih (m + d)
    have hc := ih (m + 2 * d)
    have e3 : m + d + 2 * d = m + 2 * d + d := by ring
    have e4 : m + d + d = m + 2 * d := by ring
    rw [e3, e4] at hb
    linear_combination hc + (A001566 j) * hb + ha

/-- A001566(j) = F(2^(j+1) + 1) + F(2^(j+1) - 1), the Lucas number L(2^(j+1)). -/
theorem A001566_eq (j : ℕ) :
    A001566 j = Nat.fib (2 ^ (j + 1) + 1) + Nat.fib (2 ^ (j + 1) - 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h0 := fib_step j 0
    have h1 := fib_step j 1
    have e2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    rw [e2]
    simp only [A001566]
    obtain ⟨e, he⟩ : ∃ e, 2 ^ (j + 1) = e + 1 :=
      ⟨2 ^ (j + 1) - 1, by have := Nat.one_le_two_pow (n := j + 1); omega⟩
    rw [he] at h0 h1 ih ⊢
    have s2 : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
    have s3 : 2 * (e + 1) + 1 = 2 * e + 1 + 2 := by omega
    have s4 : 0 + 2 * (e + 1) = 2 * e + 2 := by omega
    have s5 : 1 + 2 * (e + 1) = 2 * e + 1 + 2 := by omega
    have s6 : 0 + (e + 1) = e + 1 := by omega
    have s7 : 1 + (e + 1) = e + 2 := by omega
    have s8 : e + 1 + 1 = e + 2 := by omega
    rw [s2, s3]
    rw [s4, s6] at h0
    rw [s5, s7] at h1
    rw [s8, Nat.add_sub_cancel] at ih
    have f1 := fibZ_add_two e
    have f3 := fibZ_add_two (2 * e + 1)
    have f3' : (Nat.fib (2 * e + 1 + 2) : ℤ)
        = Nat.fib (2 * e + 1) + Nat.fib (2 * e + 2) := f3
    simp only [Nat.fib_zero, Nat.fib_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    -- h0 : F(2e+2) = c F(e+1);  h1 : F(2e+3) + 1 = c F(e+2);  ih : c = F(e+2) + F(e)
    linear_combination (A001566 j) * ih - (A001566 j) * f1 - 2 * h1 + h0 + f3'

/-- The index of A(n,k+2) is the index of A(n,k) plus 2*2^n, for n, k >= 1. -/
theorem index_shift (n k : ℕ) (hk : 1 ≤ k) :
    2 ^ (n - 1) * (2 * (k + 2) - 1) + 1
      = (2 ^ (n - 1) * (2 * k - 1) + 1) + 2 * 2 ^ (n - 1 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (k + 1 + 2) - 1 = 2 * k + 5 := by omega
  have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e1, e2]; ring

theorem index_shift' (n k : ℕ) (hk : 1 ≤ k) :
    2 ^ (n - 1) * (2 * (k + 1) - 1) + 1
      = (2 ^ (n - 1) * (2 * k - 1) + 1) + 2 ^ (n - 1 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
  have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e1, e2]; ring

/-- Row recurrence: A(n,k+2) = A001566(n-1)*A(n,k+1) - A(n,k) for n, k >= 1. -/
theorem row_rec (n k : ℕ) (hk : 1 ≤ k) :
    (A n (k + 2) : ℤ) = A001566 (n - 1) * A n (k + 1) - A n k := by
  have h := fib_step (n - 1) (2 ^ (n - 1) * (2 * k - 1) + 1)
  unfold A
  rw [index_shift n k hk, index_shift' n k hk]
  linear_combination h

/-- First column: A(n,1) = F(2^(n-1) + 1). -/
theorem row_one (n : ℕ) : A n 1 = Nat.fib (2 ^ (n - 1) + 1) := by
  simp [A]

/-- Second column: A(n,2) = A001566(n-1)*A(n,1) - F(2^(n-1) - 1) for n >= 1. -/
theorem row_two (n : ℕ) (hn : 1 ≤ n) :
    (A n 2 : ℤ) = A001566 (n - 1) * A n 1 - Nat.fib (2 ^ (n - 1) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hA2 : A (j + 1) 2 = Nat.fib (3 * 2 ^ j + 1) := by
    simp only [A]; congr 1; simp; ring
  have hA1 : A (j + 1) 1 = Nat.fib (2 ^ j + 1) := by
    simp [A]
  rw [hA2, hA1]
  simp only [Nat.add_sub_cancel]
  cases j with
  | zero => decide
  | succ i =>
    -- e = 2^(i+1); level i gives F(m+2e) + F(m) = c_i F(m+e); c_(i+1) = c_i^2 - 2
    have h1 := fib_step i 1
    have h2 := fib_step i (2 ^ (i + 1) + 1)
    have hc := A001566_eq i
    generalize 2 ^ (i + 1) = e at h1 h2 hc ⊢
    simp only [A001566]
    have s1 : e + 1 + 2 * e = 3 * e + 1 := by ring
    have s2 : e + 1 + e = 1 + 2 * e := by ring
    have s3 : 1 + e = e + 1 := by ring
    rw [s1, s2] at h2
    rw [s3] at h1
    simp only [Nat.fib_one, Nat.cast_one] at h1
    -- h1 : F(1+2e) + 1 = c F(e+1);  h2 : F(3e+1) + F(e+1) = c F(1+2e)
    -- hc : c = F(e+1) + F(e-1)
    linear_combination h2 + (A001566 i) * h1 - hc

/-- The ordinary generating function of row n: Sum_{k>=1} A(n,k) x^k. -/
noncomputable def rowGF (n : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (A n k : ℤ)

/-- Main theorem (g.f. of row n, denominators cleared), for n >= 1:
(Sum_{k>=1} A(n,k) x^k) * (1 - A001566(n-1)*x + x^2)
  = x*(F(2^(n-1)+1) - F(2^(n-1)-1)*x). -/
theorem row_gf (n : ℕ) (hn : 1 ≤ n) :
    rowGF n * (1 - C (A001566 (n - 1)) * X + X ^ 2)
      = X * (C (Nat.fib (2 ^ (n - 1) + 1) : ℤ)
          - C (Nat.fib (2 ^ (n - 1) - 1) : ℤ) * X) := by
  have expand : rowGF n * (1 - C (A001566 (n - 1)) * X + X ^ 2)
      = rowGF n - C (A001566 (n - 1)) * (rowGF n * X) + rowGF n * X ^ 2 := by ring
  have expand' : X * (C (Nat.fib (2 ^ (n - 1) + 1) : ℤ)
          - C (Nat.fib (2 ^ (n - 1) - 1) : ℤ) * X)
      = C (Nat.fib (2 ^ (n - 1) + 1) : ℤ) * X
          - C (Nat.fib (2 ^ (n - 1) - 1) : ℤ) * X ^ 2 := by ring
  rw [expand, expand']
  ext k
  simp only [map_add, map_sub, coeff_C_mul]
  rcases k with _ | _ | _ | k
  · simp [rowGF, coeff_mul_X_pow', coeff_X, coeff_X_pow]
  · simp [rowGF, coeff_mul_X_pow', coeff_X, coeff_X_pow, coeff_succ_mul_X, row_one]
  · have h := row_two n hn
    rw [row_one] at h
    simp [rowGF, coeff_mul_X_pow', coeff_X, coeff_X_pow, coeff_succ_mul_X, row_one]
    linear_combination h
  · have h := row_rec n (k + 1) (by omega)
    simp [rowGF, coeff_mul_X_pow', coeff_X, coeff_X_pow, coeff_succ_mul_X]
    linear_combination h

/-- The same statement as a quotient of power series over the rationals:
Sum_{k>=1} A(n,k) x^k = x*(F(2^(n-1)+1) - F(2^(n-1)-1)*x) / (1 - A001566(n-1)*x + x^2). -/
theorem row_gf_rat (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else (A n k : ℚ))
      = X * (C (Nat.fib (2 ^ (n - 1) + 1) : ℚ)
          - C (Nat.fib (2 ^ (n - 1) - 1) : ℚ) * X)
        * (1 - C ((A001566 (n - 1) : ℤ) : ℚ) * X + X ^ 2)⁻¹ := by
  have hc : constantCoeff (1 - C ((A001566 (n - 1) : ℤ) : ℚ) * X + X ^ 2) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (row_gf n hn)
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (rowGF n)
      = PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else (A n k : ℚ) := by
    ext k
    by_cases hk : k = 0 <;> simp [rowGF, hk]
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C, hmap] at h
  simpa using h

/-- The formula as printed in the entry (with A001566(n) in place of A001566(n-1))
fails for n = 1: the coefficient of x^2 on the left is 3 - 7 = -4, on the right 0. -/
theorem printed_form_fails :
    rowGF 1 * (1 - C (A001566 1) * X + X ^ 2)
      ≠ X * (C (Nat.fib (2 ^ (1 - 1) + 1) : ℤ)
          - C (Nat.fib (2 ^ (1 - 1) - 1) : ℤ) * X) := by
  intro h
  have h2 := congrArg (coeff 2) h
  have expand : rowGF 1 * (1 - C (A001566 1) * X + X ^ 2)
      = rowGF 1 - C (A001566 1) * (rowGF 1 * X) + rowGF 1 * X ^ 2 := by ring
  rw [expand] at h2
  simp [rowGF, coeff_mul_X_pow', coeff_X, coeff_succ_mul_X, A, A001566,
    Nat.fib_add_two] at h2

end A264745

#print axioms A264745.row_rec
#print axioms A264745.row_two
#print axioms A264745.row_gf
#print axioms A264745.row_gf_rat
#print axioms A264745.printed_form_fails
