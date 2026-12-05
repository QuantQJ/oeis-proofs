/-
OEIS A193679 (offset 1): 1, 2, 3, 4, 5, 12, 7, 16, 27, 80, 11, 144, ...
"Sequence related to discriminant of cyclotomic polynomials A004124."

Statements proved here.  Let K = -zeta'(2)/(2*zeta(2)^2).
(1) There is a constant C such that for every real X >= 1
      | Sum_{1 <= n <= X} log a(n) - K*X^2 | <= C * X * log(2X)^2 .
    An explicit form for integers N >= 1 is `main_nat`:
      | Sum_{n=1..N} log a(n) - K*N^2 | <= N * (1 + log N)^2 .
(2) lim_{N -> oo} (Product_{n=1..N} a(n))^(1/N^2) = exp(K).
On the way (`log_a`): log a(n) = Sum_{d | n} Lambda(d)*phi(n/d), with Lambda the von Mangoldt
function and phi the Euler totient function.

Definition used.  a(n) is defined by the second formula of the entry,
a(n) = Product_{p prime, p | n} p^(phi(n)/(p-1)) (which gives a(1) = 1 as an empty product).
The equality of this product with the first formula of the entry,
n^phi(n)/|discriminant(Phi_n(x))|, is NOT proved in this file.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Mathlib

namespace A193679

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped LSeries.notation

/-- A193679 by the product formula of the entry. -/
def a (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (Nat.totient n / (p - 1))

theorem a_pos (n : ℕ) : 0 < a n :=
  Finset.prod_pos (fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

/-! ### The identity `log a(n) = Sum_{d | n} Lambda(d) * phi(n/d)` -/

theorem sum_totient_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∑ i ∈ range (j + 1), Nat.totient (p ^ i) = p ^ j :=
  (Nat.sum_divisors_prime_pow (f := Nat.totient) hp).symm.trans (Nat.sum_totient _)

theorem log_a_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Real.log (a (p ^ k)) = ∑ d ∈ (p ^ k).divisors, Λ d * (Nat.totient (p ^ k / d) : ℝ) := by
  rw [Nat.sum_divisors_prime_pow hp]
  rcases k with _ | j
  · simp [a]
  · have hprime : (p ^ (j + 1)).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have ha : a (p ^ (j + 1)) = p ^ (p ^ j) := by
      unfold a
      rw [hprime, prod_singleton, Nat.totient_prime_pow_succ hp, Nat.mul_div_cancel _ hp1]
    rw [ha, sum_range_succ']
    simp only [pow_zero, vonMangoldt_apply_one, zero_mul, add_zero]
    have hterm : ∀ i ∈ range (j + 1),
        Λ (p ^ (i + 1)) * (Nat.totient (p ^ (j + 1) / p ^ (i + 1)) : ℝ)
          = Real.log p * (Nat.totient (p ^ (j - i)) : ℝ) := by
      intro i hi
      rw [mem_range] at hi
      rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp,
        Nat.pow_div (show i + 1 ≤ j + 1 by omega) hp.pos]
      have e : j + 1 - (i + 1) = j - i := by omega
      rw [e]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hrefl : ∑ i ∈ range (j + 1), (Nat.totient (p ^ (j - i)) : ℝ)
        = ∑ i ∈ range (j + 1), (Nat.totient (p ^ i) : ℝ) := by
      have := sum_range_reflect (fun i => (Nat.totient (p ^ i) : ℝ)) (j + 1)
      simpa using this
    rw [hrefl, ← Nat.cast_sum, sum_totient_prime_pow hp]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring

theorem a_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    a (m * n) = a m ^ Nat.totient n * a n ^ Nat.totient m := by
  unfold a
  rw [h.primeFactors_mul, prod_union ((Nat.disjoint_primeFactors hm hn).mpr h),
    Nat.totient_mul h, ← prod_pow, ← prod_pow]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p - 1 ∣ Nat.totient m := by
      have := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rwa [Nat.totient_prime hpp] at this
    obtain ⟨t, ht⟩ := hdvd
    have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
    have e1 : Nat.totient m * Nat.totient n / (p - 1) = Nat.totient m / (p - 1) * Nat.totient n := by
      rw [ht, Nat.mul_div_cancel_left _ hp1, mul_assoc, Nat.mul_div_cancel_left _ hp1]
    rw [e1, pow_mul]
  · apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p - 1 ∣ Nat.totient n := by
      have := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rwa [Nat.totient_prime hpp] at this
    obtain ⟨t, ht⟩ := hdvd
    have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
    have e2 : Nat.totient m * Nat.totient n / (p - 1) = Nat.totient n / (p - 1) * Nat.totient m := by
      rw [ht, Nat.mul_div_cancel_left _ hp1, mul_left_comm, Nat.mul_div_cancel_left _ hp1, mul_comm]
    rw [e2, pow_mul]

/-- `log a(n) = Sum_{d | n} Lambda(d) * phi(n/d)`. -/
theorem log_a (n : ℕ) :
    Real.log (a n) = ∑ d ∈ n.divisors, Λ d * (Nat.totient (n / d) : ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [a]
  | prime_pow p k hp => exact log_a_prime_pow hp k
  | coprime x y hx hy hxy ihx ihy =>
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    have hax : (a x : ℝ) ≠ 0 := by exact_mod_cast (a_pos x).ne'
    have hay : (a y : ℝ) ≠ 0 := by exact_mod_cast (a_pos y).ne'
    have hfilter : ∀ N : ℕ, ∑ d ∈ N.divisors, Λ d * (Nat.totient (N / d) : ℝ)
        = ∑ d ∈ N.divisors.filter IsPrimePow, Λ d * (Nat.totient (N / d) : ℝ) := by
      intro N
      symm
      apply sum_filter_of_ne
      intro d _ hd
      by_contra hpp
      exact hd (by rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul])
    rw [a_mul_of_coprime hx0 hy0 hxy]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hax) (pow_ne_zero _ hay), Real.log_pow, Real.log_pow, ihx, ihy,
      hfilter (x * y), Nat.mul_divisors_filter_prime_pow hxy, filter_union,
      sum_union (Nat.disjoint_divisors_filter_isPrimePow hxy), hfilter x, hfilter y, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨e, he⟩, _⟩ := hd.1
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hx0 he)
      have h1 : x * y / d = e * y := by rw [he, mul_assoc, Nat.mul_div_cancel_left _ hd0]
      have h2 : x / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
      have hcop : e.Coprime y := Nat.Coprime.coprime_dvd_left ⟨d, by rw [he, mul_comm]⟩ hxy
      rw [h1, h2, Nat.totient_mul hcop]
      push_cast
      ring
    · apply sum_congr rfl
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨e, he⟩, _⟩ := hd.1
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hy0 he)
      have h1 : x * y / d = x * e := by rw [he, mul_left_comm, Nat.mul_div_cancel_left _ hd0]
      have h2 : y / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
      have hcop : x.Coprime e := Nat.Coprime.coprime_dvd_right ⟨d, by rw [he, mul_comm]⟩ hxy
      rw [h1, h2, Nat.totient_mul hcop]
      push_cast
      ring

/-! ### Rewriting the summatory function -/

/-- The totient function as an arithmetic function with real values. -/
noncomputable def phiA : ArithmeticFunction ℝ := ⟨fun n => (Nat.totient n : ℝ), by simp⟩

/-- The identity function as an arithmetic function with real values. -/
noncomputable def idA : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ), by simp⟩

/-- The Dirichlet convolution `Lambda * mu`. -/
noncomputable def c : ArithmeticFunction ℝ := Λ * (μ : ArithmeticFunction ℝ)

theorem phiA_mul_zeta : phiA * (ζ : ArithmeticFunction ℝ) = idA := by
  ext n
  rw [coe_mul_zeta_apply]
  show ∑ i ∈ n.divisors, (Nat.totient i : ℝ) = (n : ℝ)
  rw [← Nat.cast_sum, Nat.sum_totient]

theorem phiA_eq : phiA = idA * (μ : ArithmeticFunction ℝ) := by
  rw [← phiA_mul_zeta, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

theorem log_a_eq (n : ℕ) : Real.log (a n) = (c * idA) n := by
  have h : c * idA = Λ * phiA := by
    rw [c, phiA_eq, mul_assoc, mul_comm (μ : ArithmeticFunction ℝ)]
  rw [h, log_a, mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e => Λ d * phiA e)]
  rfl

theorem sum_Ioc_idA (M : ℕ) : ∑ m ∈ Ioc 0 M, idA m = (M : ℝ) * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le M), ih]
    show _ + ((M + 1 : ℕ) : ℝ) = _
    push_cast
    ring

theorem sum_log_a (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log (a n)
      = ∑ k ∈ Ioc 0 N, c k * (((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2) := by
  simp only [log_a_eq]
  rw [sum_Ioc_mul_eq_sum_sum]
  simp only [sum_Ioc_idA]

theorem abs_c_le (k : ℕ) : |c k| ≤ Real.log k := by
  rw [c, mul_apply]
  calc |∑ x ∈ k.divisorsAntidiagonal, Λ x.1 * ((μ : ArithmeticFunction ℝ) x.2)|
      ≤ ∑ x ∈ k.divisorsAntidiagonal, |Λ x.1 * ((μ : ArithmeticFunction ℝ) x.2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ k.divisorsAntidiagonal, Λ x.1 := by
        apply sum_le_sum
        intro x _
        rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg, intCoe_apply]
        have h1 : |((μ x.2 : ℤ) : ℝ)| ≤ 1 := by
          have := @abs_moebius_le_one x.2
          exact_mod_cast this
        calc Λ x.1 * |((μ x.2 : ℤ) : ℝ)| ≤ Λ x.1 * 1 :=
              mul_le_mul_of_nonneg_left h1 vonMangoldt_nonneg
          _ = Λ x.1 := mul_one _
    _ = Real.log k := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun d _ => Λ d), vonMangoldt_sum]

/-! ### Elementary estimates -/

theorem tri_bound (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    |((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / k) ^ 2 / 2| ≤ (N : ℝ) / k / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  have h2 : (N : ℝ) / k < ((N / k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hkR]
    have hmod := Nat.mod_lt N hk
    have hdm := Nat.div_add_mod N k
    have h3 : N < (N / k + 1) * k := by
      calc N = k * (N / k) + N % k := hdm.symm
        _ < k * (N / k) + k := by omega
        _ = (N / k + 1) * k := by ring
    exact_mod_cast h3
  have hy1 : (1 : ℝ) ≤ (N : ℝ) / k := by
    rw [le_div_iff₀ hkR, one_mul]
    exact_mod_cast hkN
  have hM0 : (0 : ℝ) ≤ ((N / k : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((N / k : ℕ) : ℝ) = M at *
  generalize (N : ℝ) / k = y at *
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M + 1 - y) (by linarith : (0 : ℝ) ≤ M + y)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y - M) (by linarith : (0 : ℝ) ≤ y + M + 1)]

theorem sum_inv_le (N : ℕ) (hN : 1 ≤ N) : ∑ k ∈ Ioc 0 N, (1 : ℝ) / k ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, sum_Ioc_succ_top (le_refl 0)]
    simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [e] at h
    push_cast
    linarith

/-- The function `(2 + log x)/x`, which telescopes against `log k / k^2`. -/
noncomputable def h (x : ℝ) : ℝ := (2 + Real.log x) / x

theorem h_nonneg (N : ℕ) : 0 ≤ h N :=
  div_nonneg (by have := Real.log_natCast_nonneg N; linarith) (Nat.cast_nonneg N)

theorem tel (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 ≤ h n - h ((n : ℝ) + 1) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  generalize (n : ℝ) = x at *
  have hx0 : 0 < x := by linarith
  have hLnn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hδ : x * (Real.log (x + 1) - Real.log x) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have e : (x + 1) / x - 1 = 1 / x := by
      field_simp
      ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    rwa [mul_one_div_cancel hx0.ne'] at h2
  unfold h
  generalize Real.log (x + 1) = L1 at *
  generalize Real.log x = L0 at *
  have hH := mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) (sub_nonneg.mpr hδ)
  have key : L1 * x ≤ ((2 + L0) * (x + 1) - (2 + L1) * x) * (x + 1) := by nlinarith
  rw [← sub_nonneg]
  have e : (2 + L0) / x - (2 + L1) / (x + 1) - L1 / (x + 1) ^ 2
      = (((2 + L0) * (x + 1) - (2 + L1) * x) * (x + 1) - L1 * x) / (x * (x + 1) ^ 2) := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-- The majorant `log k / k^2`. -/
noncomputable def g (k : ℕ) : ℝ := Real.log k / (k : ℝ) ^ 2

theorem g_nonneg (k : ℕ) : 0 ≤ g k :=
  div_nonneg (Real.log_natCast_nonneg k) (by positivity)

theorem sum_g_tail (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    ∑ i ∈ range m, g (i + (N + 1)) ≤ h N - h ((N + m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have ht := tel (N + m) (by omega)
    have e0 : ((m + (N + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have e1 : g (m + (N + 1)) = Real.log (((N + m : ℕ) : ℝ) + 1) / (((N + m : ℕ) : ℝ) + 1) ^ 2 := by
      unfold g
      rw [e0]
    have e2 : ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [e1, e2]
    linarith

theorem sum_g_tail' (N : ℕ) (hN : 1 ≤ N) (m : ℕ) : ∑ i ∈ range m, g (i + (N + 1)) ≤ h N := by
  have h1 := sum_g_tail N hN m
  have h2 := h_nonneg (N + m)
  linarith

theorem summable_g_shift (N : ℕ) (hN : 1 ≤ N) : Summable (fun i => g (i + (N + 1))) :=
  summable_of_sum_range_le (fun _ => g_nonneg _) (sum_g_tail' N hN)

theorem tsum_g_tail_le (N : ℕ) (hN : 1 ≤ N) : ∑' i, g (i + (N + 1)) ≤ h N :=
  Real.tsum_le_of_sum_range_le (fun _ => g_nonneg _) (sum_g_tail' N hN)

/-- The terms of the Dirichlet series of `Lambda * mu` at `s = 2`. -/
noncomputable def f (k : ℕ) : ℝ := c k / (k : ℝ) ^ 2

theorem f_zero : f 0 = 0 := by simp [f]

theorem abs_f_le (k : ℕ) : |f k| ≤ g k := by
  unfold f g
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (abs_c_le k) (by positivity)

theorem summable_g : Summable g := (summable_nat_add_iff 2).mp (summable_g_shift 1 le_rfl)

theorem summable_f : Summable f :=
  Summable.of_norm_bounded summable_g (fun k => by rw [Real.norm_eq_abs]; exact abs_f_le k)

theorem sum_range_f (N : ℕ) : ∑ k ∈ range (N + 1), f k = ∑ k ∈ Ioc 0 N, f k := by
  induction N with
  | zero => simp [f_zero]
  | succ N ih => rw [sum_range_succ, ih, sum_Ioc_succ_top (Nat.zero_le N)]

theorem tail_bound (N : ℕ) (hN : 1 ≤ N) : |(∑' k, f k) - ∑ k ∈ Ioc 0 N, f k| ≤ h N := by
  have hsplit := summable_f.sum_add_tsum_nat_add (N + 1)
  rw [sum_range_f] at hsplit
  have hs : Summable (fun i => |f (i + (N + 1))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_f_le _) (summable_g_shift N hN)
  have e : (∑' k, f k) - ∑ k ∈ Ioc 0 N, f k = ∑' i, f (i + (N + 1)) := by linarith
  rw [e]
  calc |∑' i, f (i + (N + 1))| ≤ ∑' i, |f (i + (N + 1))| := by
        have h1 := norm_tsum_le_tsum_norm (f := fun i => f (i + (N + 1)))
          (by simpa only [Real.norm_eq_abs] using hs)
        simpa only [Real.norm_eq_abs] using h1
    _ ≤ ∑' i, g (i + (N + 1)) :=
        Summable.tsum_le_tsum (fun _ => abs_f_le _) hs (summable_g_shift N hN)
    _ ≤ h N := tsum_g_tail_le N hN

/-! ### The main estimate -/

/-- The constant `K = (1/2) * Sum_{k >= 1} (Lambda * mu)(k) / k^2`; see `K_eq`. -/
noncomputable def K : ℝ := (∑' k, f k) / 2

/-- Explicit form for integers: `|Sum_{n=1..N} log a(n) - K*N^2| ≤ N*(1 + log N)^2`. -/
theorem main_nat (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2| ≤ N * (1 + Real.log N) ^ 2 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg hNR
  have h1 : |∑ n ∈ Ioc 0 N, Real.log (a n) - (N : ℝ) ^ 2 / 2 * ∑ k ∈ Ioc 0 N, f k|
      ≤ (N : ℝ) / 2 * (Real.log N * (1 + Real.log N)) := by
    have hrew : ∑ n ∈ Ioc 0 N, Real.log (a n) - (N : ℝ) ^ 2 / 2 * ∑ k ∈ Ioc 0 N, f k
        = ∑ k ∈ Ioc 0 N, c k * ((((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2)
            - ((N : ℝ) / k) ^ 2 / 2) := by
      rw [sum_log_a N, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      rw [mem_Ioc] at hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      unfold f
      field_simp
    rw [hrew]
    calc |∑ k ∈ Ioc 0 N, c k * ((((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2)
            - ((N : ℝ) / k) ^ 2 / 2)|
        ≤ ∑ k ∈ Ioc 0 N, |c k * ((((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2)
            - ((N : ℝ) / k) ^ 2 / 2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ioc 0 N, Real.log N * ((N : ℝ) / 2 * (1 / k)) := by
          apply sum_le_sum
          intro k hk
          rw [mem_Ioc] at hk
          rw [abs_mul]
          have hc : |c k| ≤ Real.log N :=
            (abs_c_le k).trans (Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2))
          have ht := tri_bound N k hk.1 hk.2
          have e : (N : ℝ) / k / 2 = (N : ℝ) / 2 * (1 / k) := by ring
          rw [e] at ht
          exact mul_le_mul hc ht (abs_nonneg _) hL
      _ = Real.log N * ((N : ℝ) / 2) * ∑ k ∈ Ioc 0 N, (1 : ℝ) / k := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k _
          ring
      _ ≤ Real.log N * ((N : ℝ) / 2) * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (sum_inv_le N hN) (mul_nonneg hL (by positivity))
      _ = (N : ℝ) / 2 * (Real.log N * (1 + Real.log N)) := by ring
  have h2 : |(∑' k, f k) - ∑ k ∈ Ioc 0 N, f k| ≤ (2 + Real.log N) / N := tail_bound N hN
  have e : ∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2
      = (∑ n ∈ Ioc 0 N, Real.log (a n) - (N : ℝ) ^ 2 / 2 * ∑ k ∈ Ioc 0 N, f k)
        - (N : ℝ) ^ 2 / 2 * ((∑' k, f k) - ∑ k ∈ Ioc 0 N, f k) := by
    unfold K
    ring
  rw [e]
  calc |(∑ n ∈ Ioc 0 N, Real.log (a n) - (N : ℝ) ^ 2 / 2 * ∑ k ∈ Ioc 0 N, f k)
        - (N : ℝ) ^ 2 / 2 * ((∑' k, f k) - ∑ k ∈ Ioc 0 N, f k)|
      ≤ |∑ n ∈ Ioc 0 N, Real.log (a n) - (N : ℝ) ^ 2 / 2 * ∑ k ∈ Ioc 0 N, f k|
        + |(N : ℝ) ^ 2 / 2 * ((∑' k, f k) - ∑ k ∈ Ioc 0 N, f k)| := abs_sub _ _
    _ ≤ (N : ℝ) / 2 * (Real.log N * (1 + Real.log N))
        + (N : ℝ) ^ 2 / 2 * ((2 + Real.log N) / N) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 / 2)]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (N : ℝ) / 2 * (2 + 2 * Real.log N + Real.log N ^ 2) := by
        field_simp
        ring
    _ ≤ N * (1 + Real.log N) ^ 2 := by nlinarith [mul_nonneg hN0.le hL, mul_nonneg hN0.le (sq_nonneg (Real.log N))]

/-- `Sum_{n ≤ X} log a(n) = K*X^2 + O(X*log(2X)^2)` for real `X ≥ 1`. -/
theorem main_real : ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    |∑ n ∈ Ioc 0 ⌊X⌋₊, Real.log (a n) - K * X ^ 2| ≤ C * X * Real.log (2 * X) ^ 2 := by
  refine ⟨(1 + 2 * |K|) / Real.log 2 ^ 2, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hXN : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hm := main_nat ⌊X⌋₊ hN
  generalize ⌊X⌋₊ = N at *
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hLN : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
  have hLN0 : 0 ≤ Real.log N := Real.log_nonneg hNR
  have h1 : |∑ n ∈ Ioc 0 N, Real.log (a n) - K * X ^ 2|
      ≤ X * (1 + Real.log X) ^ 2 + |K| * (2 * X) := by
    have e : ∑ n ∈ Ioc 0 N, Real.log (a n) - K * X ^ 2
        = (∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2) - K * (X ^ 2 - (N : ℝ) ^ 2) := by ring
    rw [e]
    have hd : |K * (X ^ 2 - (N : ℝ) ^ 2)| ≤ |K| * (2 * X) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    have hm' : |∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2| ≤ X * (1 + Real.log X) ^ 2 := by
      refine hm.trans ?_
      apply mul_le_mul hNX _ (by positivity) hX0
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact (abs_sub _ _).trans (add_le_add hm' hd)
  have hlog2X : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) (by linarith)
  have h3 : (1 + Real.log X) * Real.log 2 ≤ Real.log (2 * X) := by
    rw [hlog2X]
    nlinarith
  have h4 : (1 + Real.log X) ^ 2 * Real.log 2 ^ 2 ≤ Real.log (2 * X) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (1 : ℝ) ≤ (1 + Real.log X) ^ 2 := by nlinarith
  have hKX : 0 ≤ |K| * X := mul_nonneg (abs_nonneg K) hX0
  have h6 : X * (1 + Real.log X) ^ 2 + |K| * (2 * X)
      ≤ (1 + 2 * |K|) * X * (1 + Real.log X) ^ 2 := by
    nlinarith [mul_nonneg hKX (sub_nonneg.mpr h5)]
  have hpos : 0 ≤ (1 + 2 * |K|) * X := by positivity
  have h7 : (1 + 2 * |K|) * X * (1 + Real.log X) ^ 2
      ≤ (1 + 2 * |K|) / Real.log 2 ^ 2 * X * Real.log (2 * X) ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (1 + 2 * |K|) * X * (1 + Real.log X) ^ 2 * Real.log 2 ^ 2
        = (1 + 2 * |K|) * X * ((1 + Real.log X) ^ 2 * Real.log 2 ^ 2) := by ring
      _ ≤ (1 + 2 * |K|) * X * Real.log (2 * X) ^ 2 := mul_le_mul_of_nonneg_left h4 hpos
  exact h1.trans (h6.trans h7)

/-! ### The constant -/

/-- `Sum_{k >= 1} (Lambda * mu)(k)/k^2 = -zeta'(2)/zeta(2)^2`. -/
theorem tsum_f_eq : ((∑' k, f k : ℝ) : ℂ) = -deriv riemannZeta 2 / riemannZeta 2 ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hΛ : LSeriesSummable ↗Λ 2 := LSeriesSummable_vonMangoldt hs
  have hμ : LSeriesSummable ↗μ 2 := LSeriesSummable_moebius_iff.mpr hs
  have hconv := LSeries_convolution' hΛ hμ
  have hLΛ := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hLμ : LSeries ↗μ 2 = (riemannZeta 2)⁻¹ := by
    have h1 := LSeries_zeta_mul_Lseries_moebius hs
    rw [LSeries_zeta_eq_riemannZeta hs] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hterm : ∀ n : ℕ, LSeries.term (↗Λ ⍟ ↗μ) 2 n = ((f n : ℝ) : ℂ) := by
    intro n
    rw [LSeries.term_def]
    by_cases hn : n = 0
    · simp [hn, f]
    · simp only [hn, ↓reduceIte]
      rw [LSeries.convolution_def]
      simp only
      unfold f c
      rw [mul_apply]
      simp only [intCoe_apply]
      push_cast
      rw [Complex.cpow_ofNat]
  rw [Complex.ofReal_tsum]
  have hL : (∑' k, ((f k : ℝ) : ℂ)) = LSeries (↗Λ ⍟ ↗μ) 2 := by
    unfold LSeries
    exact tsum_congr (fun n => (hterm n).symm)
  rw [hL, hconv, hLΛ, hLμ, ← div_eq_mul_inv, div_div, ← sq]

theorem K_eq : (K : ℂ) = -deriv riemannZeta 2 / (2 * riemannZeta 2 ^ 2) := by
  unfold K
  rw [Complex.ofReal_div, tsum_f_eq]
  push_cast
  ring

/-! ### The limit of the geometric means -/

theorem tendsto_root :
    Filter.Tendsto (fun N : ℕ => (∏ n ∈ Ioc 0 N, (a n : ℝ)) ^ (1 / (N : ℝ) ^ 2))
      Filter.atTop (nhds (Real.exp K)) := by
  have hS : ∀ N : ℕ, Real.log (∏ n ∈ Ioc 0 N, (a n : ℝ)) = ∑ n ∈ Ioc 0 N, Real.log (a n) :=
    fun N => Real.log_prod (fun n _ => by exact_mod_cast (a_pos n).ne')
  have hpos : ∀ N : ℕ, 0 < ∏ n ∈ Ioc 0 N, (a n : ℝ) :=
    fun N => prod_pos (fun n _ => by exact_mod_cast a_pos n)
  have heq : ∀ N : ℕ, (∏ n ∈ Ioc 0 N, (a n : ℝ)) ^ (1 / (N : ℝ) ^ 2)
      = Real.exp ((∑ n ∈ Ioc 0 N, Real.log (a n)) / (N : ℝ) ^ 2) := by
    intro N
    rw [Real.rpow_def_of_pos (hpos N), hS]
    congr 1
    ring
  simp only [heq]
  apply (Real.continuous_exp.tendsto K).comp
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖(∑ n ∈ Ioc 0 N, Real.log (a n)) / (N : ℝ) ^ 2 - K‖ ≤ (1 + Real.log N) ^ 2 / N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hm := main_nat N hN
    have e : (∑ n ∈ Ioc 0 N, Real.log (a n)) / (N : ℝ) ^ 2 - K
        = (∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2),
      div_le_div_iff₀ (by positivity) hNR]
    calc |∑ n ∈ Ioc 0 N, Real.log (a n) - K * (N : ℝ) ^ 2| * N
        ≤ (N * (1 + Real.log N) ^ 2) * N := mul_le_mul_of_nonneg_right hm hNR.le
      _ = (1 + Real.log N) ^ 2 * (N : ℝ) ^ 2 := by ring
  have hlim : Filter.Tendsto (fun N : ℕ => (1 + Real.log N) ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hsum := (h0.add (h1.const_mul 2)).add h2
    have hsum' : Filter.Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x) Filter.atTop
        (nhds (0 + 2 * 0 + 0)) :=
      hsum.congr (fun x => by simp only [pow_zero, pow_one, one_mul, add_zero]; ring)
    have hsum'' : Filter.Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x) Filter.atTop (nhds 0) := by
      simpa using hsum'
    exact hsum''.comp tendsto_natCast_atTop_atTop
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hlim)

/-! ### Summary -/

/-- **Main theorem.** With `K = -zeta'(2)/(2*zeta(2)^2)`:
`Sum_{n ≤ X} log a(n) = K*X^2 + O(X*log(2X)^2)` for real `X ≥ 1`, and
`(Product_{n=1..N} a(n))^(1/N^2) → exp(K)`. -/
theorem main :
    ∃ K₀ : ℝ, (K₀ : ℂ) = -deriv riemannZeta 2 / (2 * riemannZeta 2 ^ 2) ∧
      (∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        |∑ n ∈ Ioc 0 ⌊X⌋₊, Real.log (a n) - K₀ * X ^ 2| ≤ C * X * Real.log (2 * X) ^ 2) ∧
      Filter.Tendsto (fun N : ℕ => (∏ n ∈ Ioc 0 N, (a n : ℝ)) ^ (1 / (N : ℝ) ^ 2))
        Filter.atTop (nhds (Real.exp K₀)) :=
  ⟨K, K_eq, main_real, tendsto_root⟩

end A193679

#print axioms A193679.main
#print axioms A193679.main_nat
#print axioms A193679.log_a
