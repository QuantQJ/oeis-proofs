/-
Every statement of `Statements.lean` is proved here from the proof files in `Proofs/`.

For each `Statements.<Entry>.<Name> : Prop` there is one theorem below of that type, followed by
`#print axioms`.  Where a proof file has its own copy of a definition that is not equal to the
copy in `Statements.lean` by unfolding alone (recursive definitions, inductive predicates, and
A380459, which `Statements.lean` writes as in the name line of the entry and the proof file as
in its PARI program), the equality of the two copies is proved first.

Lean 4.35.0, Mathlib v4.35.0 (56a005855ea1).
-/
import Statements
import Proofs.A023887
import Proofs.A264745
import Proofs.A394725
import Proofs.A057081
import Proofs.A191107
import Proofs.A055246
import Proofs.A000531
import Proofs.A193679
import Proofs.A190314
import Proofs.A399491
import Proofs.A399755
import Proofs.A372297
import Proofs.A400252
import Proofs.A164661
import Proofs.A085640
import Proofs.A174169
import Proofs.A174171
import Proofs.A004123
import Proofs.A301921
import Proofs.A394429
import Proofs.A395621
import Proofs.A372864
import Proofs.A308247
import Proofs.A396911

/-! ## A023887 -/

theorem A023887_yanev : Statements.A023887.Yanev :=
  fun n m hn hm => A023887.yanev n m hn hm
#print axioms A023887_yanev

theorem A023887_yanevDiagonal : Statements.A023887.YanevDiagonal :=
  fun n hn => A023887.a_eq n hn
#print axioms A023887_yanevDiagonal

/-! ## A264745 -/

theorem A264745_bridge_A001566 : Statements.A264745.A001566 = A264745.A001566 := by
  funext n
  induction n with
  | zero => rw [Statements.A264745.A001566, A264745.A001566]
  | succ n ih => rw [Statements.A264745.A001566, A264745.A001566, ih]

theorem A264745_rowGF : Statements.A264745.RowGF := by
  unfold Statements.A264745.RowGF
  rw [A264745_bridge_A001566]
  exact A264745.row_gf
#print axioms A264745_rowGF

theorem A264745_printedFormFails : Statements.A264745.PrintedFormFails := by
  unfold Statements.A264745.PrintedFormFails
  rw [A264745_bridge_A001566]
  exact A264745.printed_form_fails
#print axioms A264745_printedFormFails

/-! ## A394725 -/

theorem A394725_incomparable : Statements.A394725.Incomparable :=
  ⟨A394725.twentyTwo, A394725.eighty⟩
#print axioms A394725_incomparable

/-! ## A057081 -/

theorem A057081_bridge_a_aux (n : ℕ) :
    Statements.A057081.a n = A057081.a n ∧ Statements.A057081.a (n + 1) = A057081.a (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Statements.A057081.a, A057081.a]
    · show Statements.A057081.a 1 = A057081.a 1
      rw [Statements.A057081.a, A057081.a]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show Statements.A057081.a (n + 2) = A057081.a (n + 2)
    rw [Statements.A057081.a, A057081.a, ih.1, ih.2]

theorem A057081_bridge_a : Statements.A057081.a = A057081.a :=
  funext fun n => (A057081_bridge_a_aux n).1

theorem A057081_bridge_s : Statements.A057081.s = A057081.s := by
  funext k
  unfold Statements.A057081.s A057081.s
  rw [A057081_bridge_a]

theorem A057081_nameLine : Statements.A057081.NameLine := by
  unfold Statements.A057081.NameLine
  rw [A057081_bridge_a]
  exact A057081.a_eq_chebyshev
#print axioms A057081_nameLine

theorem A057081_bala : Statements.A057081.Bala := by
  unfold Statements.A057081.Bala
  rw [A057081_bridge_s, A057081_bridge_a]
  exact A057081.bala
#print axioms A057081_bala

theorem A057081_finiteSum : Statements.A057081.FiniteSum := by
  unfold Statements.A057081.FiniteSum
  rw [A057081_bridge_s, A057081_bridge_a]
  exact A057081.finite_sum
#print axioms A057081_finiteSum

theorem A057081_infiniteSum : Statements.A057081.InfiniteSum := by
  unfold Statements.A057081.InfiniteSum
  rw [A057081_bridge_s, A057081_bridge_a]
  exact A057081.infinite_sum
#print axioms A057081_infiniteSum

/-! ## A191107 and A055246 -/

theorem Cantor_bridge_gen191107 : Statements.Cantor.Gen191107 = C2.Gen191107 := by
  funext x
  apply propext
  constructor
  · intro h
    induction h with
    | one => exact C2.Gen191107.one
    | left _ ih => exact C2.Gen191107.left ih
    | right _ ih => exact C2.Gen191107.right ih
  · intro h
    induction h with
    | one => exact Statements.Cantor.Gen191107.one
    | left _ ih => exact Statements.Cantor.Gen191107.left ih
    | right _ ih => exact Statements.Cantor.Gen191107.right ih

theorem Cantor_bridge_gen055246 : Statements.Cantor.Gen055246 = C2.Gen055246 := by
  funext x
  apply propext
  constructor
  · intro h
    induction h with
    | one => exact C2.Gen055246.one
    | left _ ih => exact C2.Gen055246.left ih
    | right _ ih => exact C2.Gen055246.right ih
  · intro h
    induction h with
    | one => exact Statements.Cantor.Gen055246.one
    | left _ ih => exact Statements.Cantor.Gen055246.left ih
    | right _ ih => exact Statements.Cantor.Gen055246.right ih

theorem Cantor_bridge_a191107 : Statements.Cantor.a191107 = C2.a191107 := by
  funext n
  unfold Statements.Cantor.a191107 C2.a191107
  rw [Cantor_bridge_gen191107]

theorem Cantor_bridge_cantorKept : Statements.Cantor.cantorKept = C2.cantorKept := by
  funext j
  induction j with
  | zero => rw [Statements.Cantor.cantorKept, C2.cantorKept]
  | succ j ih => rw [Statements.Cantor.cantorKept, C2.cantorKept, ih]

theorem Cantor_bridge_a055246 : Statements.Cantor.a055246 = C2.a055246 := by
  funext n
  unfold Statements.Cantor.a055246 C2.a055246 Statements.Cantor.cantorErased C2.cantorErased
  rw [Cantor_bridge_cantorKept]

theorem A191107_main : Statements.Cantor.A191107Main := by
  unfold Statements.Cantor.A191107Main
  rw [Cantor_bridge_a191107, Cantor_bridge_a055246]
  exact C2.A191107_main
#print axioms A191107_main

theorem A191107_exact : Statements.Cantor.A191107Exact := by
  unfold Statements.Cantor.A191107Exact
  rw [Cantor_bridge_a191107, Cantor_bridge_a055246]
  exact C2.A191107_exact
#print axioms A191107_exact

theorem A055246_name : Statements.Cantor.A055246Name := by
  unfold Statements.Cantor.A055246Name
  rw [Cantor_bridge_a055246]
  exact C2.A055246_cantor
#print axioms A055246_name

theorem A055246_main : Statements.Cantor.A055246Main := by
  unfold Statements.Cantor.A055246Main
  rw [Cantor_bridge_a055246, Cantor_bridge_a191107, Cantor_bridge_gen055246]
  exact C2.A055246_main
#print axioms A055246_main

theorem A055246_pow : Statements.Cantor.A055246Pow := by
  unfold Statements.Cantor.A055246Pow
  rw [Cantor_bridge_a055246]
  exact C2.A055246_pow
#print axioms A055246_pow

/-! ## A000531 -/

theorem A000531_jeffery : Statements.A000531.Jeffery :=
  fun n hn => A000531.main n hn
#print axioms A000531_jeffery

theorem A000531_printedFormIff : Statements.A000531.PrintedFormIff :=
  fun n hn => A000531.printed_form_iff n hn
#print axioms A000531_printedFormIff

/-! ## A193679 -/

theorem A193679_logFormula : Statements.A193679.LogFormula :=
  fun n => A193679.log_a n
#print axioms A193679_logFormula

theorem A193679_growth : Statements.A193679.Growth :=
  A193679.main
#print axioms A193679_growth

/-! ## A190314 (partial) -/

theorem A190314_seriesIdentity : Statements.A190314.SeriesIdentity :=
  fun n hn => A190314.main n hn
#print axioms A190314_seriesIdentity

/-! ## A399491 -/

theorem NegPell_bridge_P_aux (u : ℤ) (i : ℕ) :
    Statements.NegPell.P i u = NegPell.P i u ∧
      Statements.NegPell.P (i + 1) u = NegPell.P (i + 1) u := by
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Statements.NegPell.P, NegPell.P_zero]
    · show Statements.NegPell.P 1 u = NegPell.P 1 u
      rw [Statements.NegPell.P, NegPell.P_one]
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    show Statements.NegPell.P (i + 2) u = NegPell.P (i + 2) u
    rw [Statements.NegPell.P, NegPell.P_add_two, ih.1, ih.2]

theorem NegPell_bridge_P : Statements.NegPell.P = NegPell.P :=
  funext fun i => funext fun u => (NegPell_bridge_P_aux u i).1

theorem A399491_formula : Statements.A399491.Formula := by
  intro n d f hn hd h η hη j hj
  exact A399491.formula hn hd h hη j hj
#print axioms A399491_formula

theorem A399491_existsExponent : Statements.A399491.ExistsExponent := by
  intro n d f hn hd h η hη
  exact A399491.exists_exponent hn hd h hη
#print axioms A399491_existsExponent

theorem A399491_upperBound : Statements.A399491.UpperBound := by
  intro n hn
  exact A399491.a_le hn
#print axioms A399491_upperBound

/-! ## A399755 (partial) -/

theorem A399755_classCount : Statements.A399755.ClassCount := by
  intro k s d e hk hs hd h η hη he
  exact A399755.class_count hk hs hd h hη he
#print axioms A399755_classCount

theorem A399755_existsData : Statements.A399755.ExistsData := by
  intro k hk
  exact A399755.exists_data hk
#print axioms A399755_existsData

theorem A399755_pEqSinh : Statements.A399755.PEqSinh := by
  unfold Statements.A399755.PEqSinh
  rw [NegPell_bridge_P]
  exact NegPell.P_eq_sinh
#print axioms A399755_pEqSinh

theorem A399755_termIff : Statements.A399755.TermIff := by
  unfold Statements.A399755.TermIff
  rw [NegPell_bridge_P]
  intro k hk
  exact A399755.term_iff hk
#print axioms A399755_termIff

/-! ## A372297 -/

theorem A372297_bridge_move : Statements.A372297.move = A372297.move := rfl

theorem A372297_bridge_B : Statements.A372297.B = A372297.B := by
  funext k
  induction k with
  | zero => funext j; rw [Statements.A372297.B, A372297.B]
  | succ k ih => funext j; rw [Statements.A372297.B, A372297.B, ih, A372297_bridge_move]

theorem A372297_stable : Statements.A372297.Stable := by
  unfold Statements.A372297.Stable
  rw [A372297_bridge_B]
  exact A372297.B_stable
#print axioms A372297_stable

theorem A372297_fixedPoints : Statements.A372297.FixedPoints := by
  unfold Statements.A372297.FixedPoints Statements.A372297.a
  rw [A372297_bridge_B]
  exact A372297.a_eq_self_iff
#print axioms A372297_fixedPoints

theorem A372297_critMeaning : Statements.A372297.CritMeaning := by
  intro n h
  exact A372297.Crit.minFac h
#print axioms A372297_critMeaning

/-! ## A400252 -/

theorem A400252_bridge_aux (n : ℕ) :
    ∀ k, Statements.A400252.aux k n = A400252.aux k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    by_cases h : n = 0
    · subst h
      rw [Statements.A400252.aux, A400252.aux]
      simp
    · rw [Statements.A400252.aux, A400252.aux, dif_neg h, dif_neg h,
        ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt)]

theorem A400252_bridge_A276086 : Statements.A400252.A276086 = A400252.A276086 :=
  funext fun n => A400252_bridge_aux n 0

/-- The name-line form `Product_{d|n} A276086(n/d)^A349394(d)` used in `Statements.lean` equals
the PARI-program form `Product_{d|n} A276086(d)^A349394(n/d)` used in the proof file. -/
theorem A400252_bridge_A380459 : Statements.A400252.A380459 = A400252.A380459 := by
  funext n
  unfold Statements.A400252.A380459 A400252.A380459
  rw [A400252_bridge_A276086]
  refine (Nat.prod_div_divisors n
    (fun d => A400252.A276086 (n / d) ^ Statements.A400252.A349394 d)).symm.trans ?_
  refine Finset.prod_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  show A400252.A276086 (n / (n / d)) ^ A400252.A349394 (n / d) = _
  rw [Nat.div_div_self hdn hn]

theorem A400252_bridge_a : Statements.A400252.a = A400252.a := by
  funext n
  unfold Statements.A400252.a A400252.a
  rw [A400252_bridge_A380459]

theorem A400252_records : Statements.A400252.Records := by
  unfold Statements.A400252.Records Statements.A400252.IsRecord
  rw [A400252_bridge_a]
  exact A400252.records
#print axioms A400252_records

/-! ## A164661 -/

theorem A164661_integralsRational : Statements.A164661.IntegralsRational :=
  ⟨A164661.R, fun n => (A164661.integral_T n).symm⟩
#print axioms A164661_integralsRational

theorem A164661_lcmDenominators : Statements.A164661.LcmDenominators :=
  fun r hr N hN => A164661.lcm_denominators r hr N hN
#print axioms A164661_lcmDenominators

/-! ## A085640 -/

theorem A085640_formula : Statements.A085640.Formula :=
  fun n => A085640.formula n
#print axioms A085640_formula

theorem A085640_dvdOfOdd : Statements.A085640.DvdOfOdd :=
  fun m j hj => A085640.dvd_of_odd m j hj
#print axioms A085640_dvdOfOdd

/-! ## A174169 and A174171 -/

theorem A174169_gf : Statements.A174169.Gf :=
  fun a M ha0 ha1 ha hM0 hM1 hM Hinv hH => A174169.gf a M ha0 ha1 ha hM0 hM1 hM Hinv hH
#print axioms A174169_gf

theorem A174171_gf : Statements.A174171.Gf :=
  fun a M ha0 ha1 ha hM0 hM1 hM Hinv hH => A174171.gf a M ha0 ha1 ha hM0 hM1 hM Hinv hH
#print axioms A174171_gf

/-! ## A004123 and A301921 -/

theorem Bala_general : Statements.Bala.General := by
  intro G a ha k _ n hn
  exact OEISCommon.egf_periodic G a ha k n hn
#print axioms Bala_general

theorem Bala_generalTotient : Statements.Bala.GeneralTotient := by
  intro G a ha k _ n hn
  exact OEISCommon.egf_periodic_totient G a ha k n hn
#print axioms Bala_generalTotient

theorem A004123_exists : Statements.Bala.A004123Exists := by
  refine ⟨fun n => ∑ i ∈ Finset.range (n - 1 + 1),
      PowerSeries.coeff i A004123.G * OEISCommon.D i (n - 1),
    A004123.comp A004123.G, ?_, ?_⟩
  · rw [mul_comm]
    exact A004123.comp_G
  · intro n _
    rw [A004123.comp_apply]
    exact (OEISCommon.egf_coeff A004123.G (n - 1) (n - 1) le_rfl).symm
#print axioms A004123_exists

theorem A004123_periodic : Statements.Bala.A004123Periodic := by
  rintro a ⟨F, hF, ha⟩ k _ n hn1 hn
  exact ⟨A004123.periodic F hF a ha k n hn1 hn, A004123.periodic_totient F hF a ha k n hn1 hn⟩
#print axioms A004123_periodic

theorem A301921_bridge_cfQ : Statements.Bala.cfQ = A301921.cfQ := by
  funext v d
  induction d with
  | zero => funext m; rw [Statements.Bala.cfQ, A301921.cfQ]
  | succ d ih => funext m; rw [Statements.Bala.cfQ, A301921.cfQ, ih]

theorem A301921_exists : Statements.Bala.A301921Exists := by
  unfold Statements.Bala.A301921Exists Statements.Bala.IsA301921
  rw [A301921_bridge_cfQ]
  exact A301921.exists_limit
#print axioms A301921_exists

theorem A301921_periodic : Statements.Bala.A301921Periodic := by
  intro a ha k _ n hn
  unfold Statements.Bala.IsA301921 at ha
  rw [A301921_bridge_cfQ] at ha
  exact ⟨A301921.periodic a ha k n hn, A301921.periodic_totient a ha k n hn⟩
#print axioms A301921_periodic

/-! ## A394429 -/

theorem A394429_lengths7To12 : Statements.A394429.Lengths7To12 :=
  ⟨A394429.exactPeriod7, A394429.exactPeriod8, A394429.exactPeriod9, A394429.exactPeriod10,
    A394429.exactPeriod11, A394429.exactPeriod12⟩
#print axioms A394429_lengths7To12

/-! ## A395621 (partial) -/

theorem A395621_uniqueChallenger : Statements.A395621.UniqueChallenger :=
  fun k m m' a a' hk hsq hm0 hmk hm0' hmk' h h' =>
    A395621.unique_challenger k m m' a a' hk hsq hm0 hmk hm0' hmk' h h'
#print axioms A395621_uniqueChallenger

/-! ## A372864 (partial) -/

theorem A372864_twoPrimes : Statements.A372864.TwoPrimes := by
  intro p q hp hq hpq b hb
  exact A372864.main hp hq hpq b hb
#print axioms A372864_twoPrimes

theorem A372864_infinite : Statements.A372864.Infinite :=
  A372864.infinite
#print axioms A372864_infinite

/-! ## A308247 (partial) -/

theorem A308247_lowerBound7 : Statements.A308247.LowerBound7 :=
  fun d h0 h1 => A308247.main d h0 h1
#print axioms A308247_lowerBound7

/-! ## A396911 (conditional on the Gelfond-Schneider theorem, partial) -/

theorem A396911_noTies : Statements.A396911.NoTies :=
  fun hGS h j k hj hk hjk => A396911.no_ties hGS h j k hj hk hjk
#print axioms A396911_noTies

theorem A396911_noTiesCoords : Statements.A396911.NoTiesCoords :=
  fun hGS h j k hj hk hjk => A396911.no_ties_coords hGS h j k hj hk hjk
#print axioms A396911_noTiesCoords
