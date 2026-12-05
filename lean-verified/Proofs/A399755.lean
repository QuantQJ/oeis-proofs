/-
OEIS A399755: Numbers k such that the generalized Pell equation x^2 - (k^2+1)*(y^2+1) = 0 has
more than one fundamental solution in (x, y)  (offset 1; data 7, 38, 41, 117, 239, 268, ...).

Statement proved (class count): let k >= 1, write k^2 + 1 = d*s^2 with d squarefree and s > 0,
let eta = u + v*sqrt(d) be the least positive solution of u^2 - d*v^2 = -1, and let
k + s*sqrt(d) = eta^e.  Then the integer solutions (x, y) of x^2 - (k^2+1)*(y^2+1) = 0 fall into
exactly e classes (`class_count`).  Hence there is more than one class iff e >= 3
(`one_lt_class_count_iff`); e is odd.  Such d, s, eta, e exist for every k >= 1 (`exists_data`).

Reading taken for "fundamental solutions": the entry does not define the term; the number of
fundamental solutions is read as the number of classes of integer solutions, two solutions
(x, y), (x', y') being in the same class when x' + y'*sqrt(D) = (x + y*sqrt(D))*(a + b*sqrt(D))
for integers a, b with a^2 - D*b^2 = 1, where D = k^2 + 1 (relation `Rel`; the classes are the
quotient `Quot (Rel k)`, counted with `Nat.card`).

Terms: with P_j(u) = sinh(j*arsinh(u)) for odd j (`NegPell.P`, defined by P_1(u) = u,
P_3(u) = 4u^3 + 3u, P_(j+4)(u) = (4u^2+2)*P_(j+2)(u) - P_j(u); `NegPell.P_eq_sinh`), an odd j
divides e iff k = P_j(u) for some integer u >= 1 (`dvd_iff`), and for k >= 1 there is more than
one class iff k = P_j(u) for some integer u >= 1 and some odd j >= 3 (`term_iff`).

Not proved here: the counting function with the Moebius function, and a(n) ~ 4*n^3.

Elements of Z[sqrt d] are elements of Mathlib's `ℤ√d`.

Lean 4.35.0, Mathlib 56a005855ea1
-/
import Proofs.NegPellClass
import Proofs.NegPellPoly

namespace A399755

open NegPell

/-- The integer solutions (x, y) of x^2 - (k^2+1)*(y^2+1) = 0. -/
abbrev Sol (k : ℤ) : Type := {p : ℤ × ℤ // p.1 ^ 2 - (k ^ 2 + 1) * (p.2 ^ 2 + 1) = 0}

/-- q = (x', y') arises from p = (x, y) by x' + y' sqrt(D) = (x + y sqrt(D)) (a + b sqrt(D))
with a^2 - D b^2 = 1, D = k^2 + 1. -/
def Rel (k : ℤ) (p q : Sol k) : Prop :=
  ∃ a b : ℤ, a ^ 2 - (k ^ 2 + 1) * b ^ 2 = 1 ∧
    q.1.1 = a * p.1.1 + (k ^ 2 + 1) * b * p.1.2 ∧ q.1.2 = b * p.1.1 + a * p.1.2

variable {k s d : ℤ}

/-- The solution (s*d*t, y) attached to y + t*sqrt(d) of norm -1. -/
def mkSol (h : k ^ 2 + 1 = d * s ^ 2) (z : ℤ√d) (hz : z.norm = -1) : Sol k :=
  ⟨(s * d * z.im, z.re), by
    show (s * d * z.im) ^ 2 - (k ^ 2 + 1) * (z.re ^ 2 + 1) = 0
    linear_combination (-(z.re ^ 2 + 1)) * h - d * s ^ 2 * norm_eq hz⟩

theorem exists_z (hs : 0 < s) (hd : Squarefree d) (h : k ^ 2 + 1 = d * s ^ 2) (p : Sol k) :
    ∃ z : ℤ√d, z.norm = -1 ∧ p.1 = (s * d * z.im, z.re) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  simp only at hp ⊢
  have h1 : s ^ 2 ∣ x ^ 2 := ⟨d * (y ^ 2 + 1), by linear_combination hp + (y ^ 2 + 1) * h⟩
  obtain ⟨x1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h1
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have h2 : x1 ^ 2 = d * (y ^ 2 + 1) :=
    mul_left_cancel₀ hs2 (by linear_combination hp + (y ^ 2 + 1) * h)
  have h3 : d ∣ x1 ^ 2 := ⟨y ^ 2 + 1, h2⟩
  obtain ⟨t, rfl⟩ := (hd.dvd_pow_iff_dvd two_ne_zero).mp h3
  have h4 : d * t ^ 2 = y ^ 2 + 1 :=
    mul_left_cancel₀ hd.ne_zero (by linear_combination h2)
  refine ⟨⟨y, t⟩, ?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    show y * y - d * t * t = -1
    linear_combination (-1 : ℤ) * h4
  · show (s * (d * t), y) = (s * d * t, y)
    rw [mul_assoc]

theorem rel_of_mul (h : k ^ 2 + 1 = d * s ^ 2) {z z' u : ℤ√d} (hz : z.norm = -1)
    (hz' : z'.norm = -1) (hu : IsU s u) (hmul : u * z = z') :
    Rel k (mkSol h z hz) (mkSol h z' hz') := by
  obtain ⟨b, hb⟩ := hu.2
  have hn := Zsqrtd.norm_def u
  rw [hu.1, hb] at hn
  subst hmul
  refine ⟨u.re, b, ?_, ?_, ?_⟩
  · linear_combination (-1 : ℤ) * hn - b ^ 2 * h
  · show s * d * (u * z).im = u.re * (s * d * z.im) + (k ^ 2 + 1) * b * z.re
    rw [Zsqrtd.im_mul, hb]
    linear_combination (-(b * z.re)) * h
  · show (u * z).re = b * (s * d * z.im) + u.re * z.re
    rw [Zsqrtd.re_mul, hb]
    ring

theorem mul_of_rel (hs : 0 < s) (hd0 : d ≠ 0) (h : k ^ 2 + 1 = d * s ^ 2) {z z' : ℤ√d}
    (hz : z.norm = -1) (hz' : z'.norm = -1) (hr : Rel k (mkSol h z hz) (mkSol h z' hz')) :
    ∃ u : ℤ√d, IsU s u ∧ u * z = z' := by
  obtain ⟨a, b, hab, h1, h2⟩ := hr
  change s * d * z'.im = a * (s * d * z.im) + (k ^ 2 + 1) * b * z.re at h1
  change z'.re = b * (s * d * z.im) + a * z.re at h2
  refine ⟨⟨a, s * b⟩, ⟨?_, ⟨b, rfl⟩⟩, ?_⟩
  · rw [Zsqrtd.norm_def]
    show a * a - d * (s * b) * (s * b) = 1
    linear_combination hab + b ^ 2 * h
  · apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul]
      show a * z.re + d * (s * b) * z.im = z'.re
      rw [h2]; ring
    · rw [Zsqrtd.im_mul]
      show a * z.im + s * b * z.re = z'.im
      apply mul_left_cancel₀ (mul_ne_zero hs.ne' hd0)
      linear_combination (-1 : ℤ) * h1 - (b * z.re) * h

/-- p lies in the class with exponent 2c+1. -/
abbrev Cls (h : k ^ 2 + 1 = d * s ^ 2) (η : ℤ√d) (p : Sol k) (c : ℕ) : Prop :=
  ∃ (z u : ℤ√d) (hz : z.norm = -1), p = mkSol h z hz ∧ IsU s u ∧ u * z = η ^ (2 * c + 1)

/-- Class count: the solutions of x^2 - (k^2+1)*(y^2+1) = 0 form exactly e classes, where
k^2 + 1 = d*s^2 with d squarefree and k + s*sqrt(d) = eta^e. -/
theorem class_count {e : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : Squarefree d)
    (h : k ^ 2 + 1 = d * s ^ 2) {η : ℤ√d} (hη : IsLeast d η) (he : (⟨k, s⟩ : ℤ√d) = η ^ e) :
    Nat.card (Quot (Rel k)) = e := by
  obtain ⟨he0, hθ, hmin⟩ := structure_of_eq hk hs h hη.1 he
  have hd0 : d ≠ 0 := hd.ne_zero
  have hsd : s * d ≠ 0 := mul_ne_zero hs.ne' hd0
  have hrep : ∀ c, Cls h η (mkSol h (η ^ (2 * c + 1)) (hη.1.odd_pow c).2.2) c :=
    fun c => ⟨_, 1, _, rfl, isU_one s, one_mul _⟩
  have hex : ∀ p : Sol k, ∃ c, c < e ∧ Cls h η p c := by
    intro p
    obtain ⟨z, hz, hp⟩ := exists_z hs hd h p
    obtain ⟨u, c, hu, hc, huz⟩ := reach_of_norm hη he0 hθ hz
    exact ⟨c, hc, z, u, hz, Subtype.ext hp, hu, huz⟩
  have hinv : ∀ (p q : Sol k) (c : ℕ), Rel k p q → (Cls h η p c ↔ Cls h η q c) := by
    intro p q c hr
    constructor
    · rintro ⟨z, u, hz, rfl, hu, huz⟩
      obtain ⟨z', hz', hq⟩ := exists_z hs hd h q
      have hq' : q = mkSol h z' hz' := Subtype.ext hq
      subst hq'
      obtain ⟨v, hv, hvz⟩ := mul_of_rel hs hd0 h hz hz' hr
      refine ⟨z', u * star v, hz', rfl, isU_mul hu (isU_conj hv), ?_⟩
      rw [← hvz, mul_assoc, ← mul_assoc (star v), isU_star_mul hv, one_mul, huz]
    · rintro ⟨z', u, hz', rfl, hu, huz⟩
      obtain ⟨z, hz, hp⟩ := exists_z hs hd h p
      have hp' : p = mkSol h z hz := Subtype.ext hp
      subst hp'
      obtain ⟨v, hv, hvz⟩ := mul_of_rel hs hd0 h hz hz' hr
      refine ⟨z, u * v, hz, rfl, isU_mul hu hv, ?_⟩
      rw [mul_assoc, hvz, huz]
  have huniq : ∀ (p : Sol k) (c c' : ℕ), c < e → c' < e → Cls h η p c → Cls h η p c' →
      c = c' := by
    rintro p c c' hc hc' ⟨z, u, hz, rfl, hu, huz⟩ ⟨z', u', hz', hpz, hu', huz'⟩
    have hzz : z = z' := by
      have h1 := congrArg (fun q : Sol k => q.1.1) hpz
      have h2 := congrArg (fun q : Sol k => q.1.2) hpz
      change s * d * z.im = s * d * z'.im at h1
      change z.re = z'.re at h2
      exact Zsqrtd.ext h2 (mul_left_cancel₀ hsd h1)
    subst hzz
    have hzeq : z = star u * η ^ (2 * c + 1) := by
      rw [← huz, ← mul_assoc, isU_star_mul hu, one_mul]
    have key : (u' * star u) * η ^ (2 * c + 1) = η ^ (2 * c' + 1) := by
      rw [mul_assoc, ← hzeq, huz']
    exact exp_unique hη.1 hmin (isU_mul hu' (isU_conj hu)) hc hc' key
  have hG : Function.Bijective (fun c : Fin e =>
      (Quot.mk (Rel k) (mkSol h (η ^ (2 * c.1 + 1)) (hη.1.odd_pow c.1).2.2) :
        Quot (Rel k))) := by
    constructor
    · intro c c' hcc
      have hf : Cls h η (mkSol h (η ^ (2 * c.1 + 1)) (hη.1.odd_pow c.1).2.2) c.1
          = Cls h η (mkSol h (η ^ (2 * c'.1 + 1)) (hη.1.odd_pow c'.1).2.2) c.1 :=
        congrArg (Quot.lift (fun p => Cls h η p c.1)
          (fun p q hr => propext (hinv p q c.1 hr))) hcc
      exact Fin.ext (huniq _ _ _ c.2 c'.2 (hf.mp (hrep c.1)) (hrep c'.1))
    · intro q
      obtain ⟨p, rfl⟩ := Quot.exists_rep q
      obtain ⟨c, hc, z, u, hz, rfl, hu, huz⟩ := hex p
      exact ⟨⟨c, hc⟩, (Quot.sound (rel_of_mul h hz _ hu huz)).symm⟩
  exact (Nat.card_eq_of_bijective _ hG).symm.trans (Nat.card_fin e)

/-- There is more than one class iff e >= 3. -/
theorem one_lt_class_count_iff {e : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : Squarefree d)
    (h : k ^ 2 + 1 = d * s ^ 2) {η : ℤ√d} (hη : IsLeast d η) (he : (⟨k, s⟩ : ℤ√d) = η ^ e) :
    1 < Nat.card (Quot (Rel k)) ↔ 3 ≤ e := by
  rw [class_count hk hs hd h hη he]
  have hn : (⟨k, s⟩ : ℤ√d).norm = -1 := by
    rw [Zsqrtd.norm_def]
    show k * k - d * s * s = -1
    linear_combination h
  obtain ⟨i, hi⟩ := odd_of_norm_pow hη.1.2.2 (by rw [← he]; exact hn)
  omega

/-- For every k >= 1 the data d, s, eta, e of `class_count` exist. -/
theorem exists_data (hk : 0 < k) :
    ∃ (d s : ℤ) (η : ℤ√d) (e : ℕ), 0 < s ∧ Squarefree d ∧ k ^ 2 + 1 = d * s ^ 2 ∧
      IsLeast d η ∧ (⟨k, s⟩ : ℤ√d) = η ^ e := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree (n ^ 2 + 1)
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hab; simp at hab
    · exact h0
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have h : (n : ℤ) ^ 2 + 1 = (a : ℤ) * (b : ℤ) ^ 2 := by
    have h1 : ((b ^ 2 * a : ℕ) : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by rw [hab]
    push_cast at h1
    linarith
  have hP : PosSol (a : ℤ) (⟨n, b⟩ : ℤ√(a : ℤ)) := by
    refine ⟨hk, hb', ?_⟩
    rw [Zsqrtd.norm_def]
    show (n : ℤ) * n - a * b * b = -1
    linear_combination h
  obtain ⟨η, hη⟩ := exists_isLeast ⟨_, hP⟩
  obtain ⟨j, hj⟩ := exists_odd_pow hη hP
  exact ⟨a, b, η, 2 * j + 1, hb', Int.squarefree_natCast.mpr ha, h, hη, hj⟩

/-- An odd j = 2i+1 divides e iff k = P_j(u) for some integer u >= 1. -/
theorem dvd_iff {e : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : Squarefree d)
    (h : k ^ 2 + 1 = d * s ^ 2) {η : ℤ√d} (hη : IsLeast d η) (he : (⟨k, s⟩ : ℤ√d) = η ^ e)
    (i : ℕ) : (2 * i + 1) ∣ e ↔ ∃ u : ℤ, 0 < u ∧ k = P i u := by
  have hn : (⟨k, s⟩ : ℤ√d).norm = -1 := by
    rw [Zsqrtd.norm_def]
    show k * k - d * s * s = -1
    linear_combination h
  constructor
  · rintro ⟨m, hm⟩
    have hodd : Odd e := odd_of_norm_pow hη.1.2.2 (by rw [← he]; exact hn)
    rw [hm] at hodd
    obtain ⟨r, hr⟩ := (Nat.odd_mul.mp hodd).2
    have hξ := hη.1.odd_pow r
    refine ⟨(η ^ (2 * r + 1)).re, hξ.1, ?_⟩
    rw [← re_pow_odd hξ.2.2, ← pow_mul, ← hr, mul_comm m (2 * i + 1), ← hm, ← he]
  · rintro ⟨u, hu, hku⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = n := ⟨u.toNat, (Int.toNat_of_nonneg hu.le).symm⟩
    obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree (n ^ 2 + 1)
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0] at hab; simp at hab
      · exact h0
    have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    have h1 : (n : ℤ) ^ 2 + 1 = (a : ℤ) * (b : ℤ) ^ 2 := by
      have h2 : ((b ^ 2 * a : ℕ) : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by rw [hab]
      push_cast at h2
      linarith
    have hξ : PosSol (a : ℤ) (⟨n, b⟩ : ℤ√(a : ℤ)) := by
      refine ⟨hu, hb', ?_⟩
      rw [Zsqrtd.norm_def]
      show (n : ℤ) * n - a * b * b = -1
      linear_combination h1
    have hp := hξ.odd_pow i
    have hre : ((⟨n, b⟩ : ℤ√(a : ℤ)) ^ (2 * i + 1)).re = k := by
      rw [re_pow_odd hξ.2.2, hku]
    have E := hp.eq
    rw [hre] at E
    have him := hp.2.1
    have hdpos := hη.1.d_pos
    obtain ⟨dn, rfl⟩ : ∃ dn : ℕ, d = dn := ⟨d.toNat, (Int.toNat_of_nonneg hdpos.le).symm⟩
    obtain ⟨sn, rfl⟩ : ∃ sn : ℕ, s = sn := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ((⟨n, b⟩ : ℤ√(a : ℤ)) ^ (2 * i + 1)).im = t :=
      ⟨_, (Int.toNat_of_nonneg him.le).symm⟩
    rw [ht] at E him
    have hnat : a * t ^ 2 = dn * sn ^ 2 := by
      have h3 : (a : ℤ) * (t : ℤ) ^ 2 = dn * (sn : ℤ) ^ 2 := by linear_combination h - E
      exact_mod_cast h3
    have had : a = dn :=
      sqfree_unique ha (Int.squarefree_natCast.mp hd) (by exact_mod_cast hs)
        (by exact_mod_cast him) hnat
    subst had
    obtain ⟨m, hm⟩ := exists_odd_pow hη hξ
    have hts : (t : ℤ) = sn := by
      have h2 : (t : ℤ) ^ 2 = (sn : ℤ) ^ 2 := by
        have h3 : (a : ℤ) * (t : ℤ) ^ 2 = a * (sn : ℤ) ^ 2 := by exact_mod_cast hnat
        exact mul_left_cancel₀ hdpos.ne' h3
      exact (sq_eq_sq₀ him.le hs.le).mp h2
    have hpow : (⟨(n : ℤ), (b : ℤ)⟩ : ℤ√(a : ℤ)) ^ (2 * i + 1)
        = η ^ ((2 * m + 1) * (2 * i + 1)) := by
      rw [pow_mul, ← hm]
    have hks : (⟨k, (sn : ℤ)⟩ : ℤ√(a : ℤ)) = (⟨(n : ℤ), (b : ℤ)⟩ : ℤ√(a : ℤ)) ^ (2 * i + 1) :=
      Zsqrtd.ext hre.symm (by rw [ht]; exact hts.symm)
    rw [he, hpow] at hks
    have hinj := (im_pow_strictMono hη.1).injective (congrArg Zsqrtd.im hks)
    exact ⟨2 * m + 1, by rw [hinj]; ring⟩

/-- For k >= 1: the equation has more than one class iff k = P_j(u) for some integer u >= 1
and some odd j = 2i+1 >= 3. -/
theorem term_iff {k : ℤ} (hk : 0 < k) :
    1 < Nat.card (Quot (Rel k)) ↔ ∃ i : ℕ, 1 ≤ i ∧ ∃ u : ℤ, 0 < u ∧ k = P i u := by
  obtain ⟨d, s, η, e, hs, hd, h, hη, he⟩ := exists_data hk
  rw [one_lt_class_count_iff hk hs hd h hη he]
  have hn : (⟨k, s⟩ : ℤ√d).norm = -1 := by
    rw [Zsqrtd.norm_def]
    show k * k - d * s * s = -1
    linear_combination h
  have hodd : Odd e := odd_of_norm_pow hη.1.2.2 (by rw [← he]; exact hn)
  constructor
  · intro h3
    obtain ⟨i, hi⟩ := hodd
    exact ⟨i, by omega, (dvd_iff hk hs hd h hη he i).mp ⟨1, by omega⟩⟩
  · rintro ⟨i, hi, hu⟩
    have hdvd := (dvd_iff hk hs hd h hη he i).mpr hu
    have he0 : 0 < e := (structure_of_eq hk hs h hη.1 he).1
    have := Nat.le_of_dvd he0 hdvd
    omega

end A399755

#print axioms A399755.class_count
#print axioms A399755.one_lt_class_count_iff
#print axioms A399755.exists_data
#print axioms A399755.dvd_iff
#print axioms A399755.term_iff
#print axioms NegPell.P_eq_sinh
