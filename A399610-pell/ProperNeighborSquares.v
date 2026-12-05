From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Definition largestProper (n d : Z) :=
  0 < d < n /\ (d | n) /\
  forall c, 0 < c < n -> (c | n) -> c <= d.

Definition member (k : Z) :=
  exists l m r a b, largestProper (k-1) l /\ largestProper k m /\
    largestProper (k+1) r /\ l+m=a*a /\ m+r=b*b.

Lemma cofactor_bound (n d p c q : Z) :
  n=d*p -> n=c*q -> 0<d<c -> c<n -> 1<q<p.
Proof.
  intros E F [D C] H. assert (Q:1<q).
  { destruct (Z_lt_ge_dec 1 q);[assumption|].
    assert (c*q<=c*1) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
  split;[exact Q|]. destruct (Z_lt_ge_dec q p);[assumption|].
  assert (d*p<=d*q) by (apply Z.mul_le_mono_nonneg_l;lia).
  assert (d*q<c*q) by (apply Z.mul_lt_mono_pos_r;lia). lia.
Qed.

Lemma divisors_in_progression t (T : 0<=t) :
  largestProper (210*t+5) (42*t+1) /\
  largestProper (210*t+6) (105*t+3) /\
  largestProper (210*t+7) (30*t+1).
Proof.
  unfold largestProper. repeat split; try lia.
  - exists 5; ring.
  - intros c C [q Q]. destruct (Z_le_gt_dec c (42*t+1)); [lia|].
    assert (1<q<5) by (eapply cofactor_bound with (n:=210*t+5)
      (d:=42*t+1) (c:=c); try ring; try nia; lia).
    assert (q=2 \/ q=3 \/ q=4) by lia.
    destruct H0 as [E|[E|E]]; subst q; lia.
  - exists 2; ring.
  - intros c C [q Q]. destruct (Z_le_gt_dec c (105*t+3)); [lia|].
    assert (1<q<2) by (eapply cofactor_bound with (n:=210*t+6)
      (d:=105*t+3) (c:=c); try ring; try nia; lia). lia.
  - exists 7; ring.
  - intros c C [q Q]. destruct (Z_le_gt_dec c (30*t+1)); [lia|].
    assert (1<q<7) by (eapply cofactor_bound with (n:=210*t+7)
      (d:=30*t+1) (c:=c); try ring; try nia; lia).
    assert (q=2 \/ q=3 \/ q=4 \/ q=5 \/ q=6) by lia.
    destruct H0 as [E|[E|[E|[E|E]]]]; subst q; lia.
Qed.

Definition good (t a b: Z) := a>0 /\ b>0 /\ a*a=147*t+4 /\ b*b=135*t+4.
Definition nextA a b := 51841*a+54096*b.
Definition nextB a b := 49680*a+51841*b.
Definition nextT t a b := t+18282240*a*a+38154976*a*b+19907328*b*b.

Lemma step t a b : good t a b ->
  good (nextT t a b) (nextA a b) (nextB a b) /\ t<nextT t a b.
Proof.
  intros [A [B [E F]]]. unfold good,nextT,nextA,nextB.
  repeat split; try lia.
Qed.

Lemma arbitrarily_large m : exists t a b, Z.of_nat m<=t /\ good t a b.
Proof.
  induction m as [|m IH].
  - exists 0,2,2. unfold good. repeat split;lia.
  - destruct IH as (t&a&b&H&G). destruct (step t a b G) as [K J].
    exists (nextT t a b),(nextA a b),(nextB a b).
    rewrite Nat2Z.inj_succ. split; [lia|exact K].
Qed.

Definition composite (n:Z) := exists u v, 1<u /\ 1<v /\ n=u*v.

Theorem infinitely_many_composite_neighbor_terms (bound:nat) :
  exists k, Z.of_nat bound<k /\ member k /\ composite (k-1) /\ composite (k+1).
Proof.
  destruct (arbitrarily_large (S bound)) as (t&a&b&H&A&B&E&F).
  rewrite Nat2Z.inj_succ in H. pose proof (Nat2Z.is_nonneg bound).
  exists (210*t+6). split;[lia|].
  destruct (divisors_in_progression t ltac:(lia)) as [L [M R]].
  split.
  - exists (42*t+1),(105*t+3),(30*t+1),a,b.
    replace (210*t+6-1) with (210*t+5) by ring.
    replace (210*t+6+1) with (210*t+7) by ring.
    split;[exact L|]. split;[exact M|]. split;[exact R|]. split;lia.
  - split.
    + exists 5,(42*t+1);repeat split;lia.
    + exists 7,(30*t+1);repeat split;lia.
Qed.
Print Assumptions infinitely_many_composite_neighbor_terms.
