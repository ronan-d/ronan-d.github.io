From Corelib Require Import Nat.
From Equations Require Import Equations.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Parameter T: Set.

Parameter T_eq : forall x y : T, {x = y} + {x <> y}.

Inductive is_subseq : list T -> list T -> Prop :=
| nil_subseq_nil : is_subseq [] []
| subseq_take x l1 l2 : is_subseq l1 l2 -> is_subseq (x :: l1) (x :: l2)
| subseq_skip x l1 l2 : is_subseq l1 l2 -> is_subseq l1 (x :: l2).

Theorem nil_subseq_l : forall l, is_subseq [] l.
Proof.
  induction l as [|x l' IH].
  - exact nil_subseq_nil.
  - apply subseq_skip.
    exact IH.
Qed.

Theorem cons_not_subseq_nil x l : ~is_subseq (x :: l) [].
Proof.
  intro.
  inversion H.
Qed.

Theorem tail_of_subseq_is_subseq : forall x l1 l2,
  is_subseq (x :: l1) l2 -> is_subseq l1 l2.
Proof.
  intros.
  generalize dependent l1.
  generalize dependent x.
  induction l2 as [|x2 l2' IH2].
  {
    intros.
    inversion H.
  }
  intros.
  inversion H; clear H; subst.
  - apply subseq_skip.
    assumption.
  - apply subseq_skip.
    apply IH2 in H2.
    exact H2.
Qed.  

Fixpoint is_subseq_rec (l1 l2 : list T) : bool := match l1, l2 with
| [], _ => true
| x1 :: l1', [] => false
| x1 :: l1', x2 :: l2' =>
    match T_eq x1 x2 with
    | left _ => is_subseq_rec l1' l2'
    | right _ => is_subseq_rec (x1 :: l1') l2'
    end
end.

Lemma is_subseq_rec_lemma1 : forall l1 l2 x,
  is_subseq_rec (x :: l1) l2 = true -> is_subseq_rec l1 l2 = true.
Proof.
  intros l1 l2.
  generalize dependent l1.
  induction l2 as [|x2 l2'].
  - intros.
    cbn in H.
    discriminate.
  - intros.
    assert (is_subseq_rec l1 l2' = true).
    {
      cbn in H.
      destruct (T_eq x x2).
      - assumption.
      - apply IHl2' in H.
        exact H.
    }
    destruct l1 as [|x1 l1'].
    + reflexivity.
    + cbn.
      destruct (T_eq x1 x2).
      * apply IHl2' in H0.
        exact H0.
      * assumption.
Qed.

Lemma is_subseq_rec_lemma2 : forall l1 l2 x,
  is_subseq_rec l1 l2 = true -> is_subseq_rec l1 (x :: l2) = true.
Proof.
  induction l1 as [|x1 l1'].
  - intros.
    cbn.
    reflexivity.
  - intros.
    cbn.
    destruct (T_eq x1 x). 2: assumption.
    destruct l2 as [|x2 l2']. cbn in H. discriminate.
    apply IHl1'.
    cbn in H.
    destruct (T_eq x1 x2).
    * assumption.
    * apply is_subseq_rec_lemma1 in H.
      exact H.
Qed.

Theorem is_subseq_rec_correct l1 l2 :
  is_subseq l1 l2 <-> is_subseq_rec l1 l2 = true.
Proof.
  split; intro.
  - induction H.
    + reflexivity.
    + cbn.
      destruct (T_eq x x); intuition.
    + destruct l1 as [|x1 l1']. reflexivity.
      cbn.
      destruct (T_eq x1 x).
      * apply is_subseq_rec_lemma1 in IHis_subseq.
        assumption.
      * assumption.
  - generalize dependent l1.
    induction l2 as [|x2 l2'].
    + destruct l1.
      * intro. exact nil_subseq_nil.
      * intro. cbn in H.
        discriminate.
    + destruct l1 as [|x1 l1']; intro.
      * apply subseq_skip.
        apply IHl2'.
        destruct l2'; reflexivity.
      * cbn in H.
        destruct (T_eq x1 x2).
        -- subst x2.
           apply subseq_take.
           apply IHl2'.
           assumption.
        -- apply subseq_skip.
           apply IHl2'.
           assumption.
Qed.

Inductive presence_tag :=
| both
| only_left
| only_right.

Definition diff := list (presence_tag * T).

Definition extract_left (d : diff) : list T :=
  map snd (filter (fun '(t, _) => match t with
  | only_left | both => true
  | only_right => false
  end) d).

Theorem extract_left_app : forall d1 d2,
  extract_left (d1 ++ d2) = extract_left d1 ++ extract_left d2.
Proof.
  unfold extract_left.
  intros.
  rewrite filter_app.
  rewrite map_app.
  reflexivity.
Qed.

Definition present_in_right (x : presence_tag * T) : bool := match fst x with
| both | only_right => true
| only_left => false
end.

Definition extract_right (d : diff) : list T :=
  map snd (filter (fun '(t, _) => match t with
  | only_right | both => true
  | only_left => false
  end) d).

Theorem extract_right_app : forall d1 d2,
  extract_right (d1 ++ d2) = extract_right d1 ++ extract_right d2.
Proof.
  unfold extract_right.
  intros.
  rewrite filter_app.
  rewrite map_app.
  reflexivity.
Qed.

Definition present_in_both (x : presence_tag * T) : bool := match fst x with
| both => true
| only_left | only_right => false
end.

Definition extract_common (d : diff) : list T := map snd (filter present_in_both d).

Definition is_common_subseq s l1 l2 := is_subseq s l1 /\ is_subseq s l2.

Theorem extract_common_is_common_subseq : forall d,
  is_common_subseq (extract_common d) (extract_left d) (extract_right d).
Proof.
  induction d as [| x d' IH].
  - cbn.
    split; exact nil_subseq_nil.
  - destruct x as [tag x].
    split.
    + destruct IH as [IH _].
      destruct tag.
      * cbn.
        apply subseq_take.
        exact IH.
      * cbn.
        apply subseq_skip.
        exact IH.
      * cbn.
        exact IH.
    + destruct IH as [_ IH].
      destruct tag.
      * cbn.
        apply subseq_take.
        exact IH.
      * exact IH.
      * cbn.
        apply subseq_skip.
        exact IH.
Qed.

Definition is_pseudo_diff d l1 l2 : Prop := extract_left d = l1 /\ extract_right d = l2.

Definition is_lcs s l1 l2 :=
  is_common_subseq s l1 l2 /\
  forall s0, is_common_subseq s0 l1 l2 -> length s0 <= length s.

Definition longest (l1 l2 : list T) := if length l1 <=? length l2 then l2 else l1.

Fixpoint lcs_rec (l1 l2 : list T) := match l1 with
| [] => []
| x1 :: l1' => (fix f l2 := match l2 with
  | [] => []
  | x2 :: l2' =>
      if T_eq x1 x2 then
        x1 :: (lcs_rec l1' l2')
      else
        longest (lcs_rec l1' l2) (f l2')
  end) l2
end.

Lemma lcs_rec_nil_l : forall l, lcs_rec [] l = [].
Proof.
  intros.
  reflexivity.  
Qed.

Lemma lcs_rec_l_nil : forall l, lcs_rec l [] = [].
Proof.
  intros.
  destruct l; reflexivity.
Qed.

Lemma lcs_rec_cons_cons : forall x1 l1' x2 l2',  lcs_rec (x1 :: l1') (x2 :: l2') =
  if T_eq x1 x2 then
    x1 :: (lcs_rec l1' l2')
  else
    longest (lcs_rec l1' (x2 :: l2')) (lcs_rec (x1 :: l1') l2').
Proof.
  intros.
  reflexivity.
Qed.

Opaque lcs_rec.

Theorem lcs_rec_is_common_subseq : forall l1 l2, is_common_subseq (lcs_rec l1 l2) l1 l2.
Proof.
  induction l1 as [|x1 l1' IH1].
  - intros.
    split.
    + rewrite lcs_rec_nil_l.
      exact nil_subseq_nil.
    + rewrite lcs_rec_nil_l.
      apply nil_subseq_l.
  - induction l2 as [|x2 l2' IH2].
    + split; rewrite lcs_rec_l_nil; apply nil_subseq_l.
    + split.
      * rewrite lcs_rec_cons_cons.
        destruct (T_eq x1 x2).
        -- apply subseq_take.
           apply IH1.
        -- unfold longest.
           destruct (length (lcs_rec l1' (x2 :: l2')) <=? length (lcs_rec (x1 :: l1') l2')).
           ++ apply IH2.
           ++ apply subseq_skip.
              apply IH1.
      * rewrite lcs_rec_cons_cons.
        destruct (T_eq x1 x2).
        -- subst x2.
           apply subseq_take.
           apply IH1.
        -- unfold longest.
           destruct (length (lcs_rec l1' (x2 :: l2')) <=? length (lcs_rec (x1 :: l1') l2')).
           ++ apply subseq_skip.
              apply IH2.
           ++ apply IH1.
Qed.

Theorem lcs_rec_is_longest : forall l1 l2, forall s0,
  is_common_subseq s0 l1 l2 -> length s0 <= length (lcs_rec l1 l2).
Proof.
  induction l1 as [|x1 l1' IH1].
  {
    intros.
    rewrite lcs_rec_nil_l.
    destruct H as [H _].
    inversion H.
    apply le_n.
  }
  induction l2 as [|x2 l2' IH2].
  {
    intros.
    rewrite lcs_rec_l_nil.
    destruct H as [_ H].
    inversion H.
    apply le_n.
  }
  intros.
  rewrite lcs_rec_cons_cons.
  destruct (T_eq x1 x2).
  - cbn.
    subst x2.
    destruct H as [Hl Hr].
    inversion Hl; clear Hl; subst; inversion Hr; clear Hr; subst.
    + cbn.
      apply le_n_S.
      apply IH1.
      split; assumption.
    + cbn.
      apply le_n_S.
      apply tail_of_subseq_is_subseq in H2.
      apply IH1.
      split; assumption.
    + cbn.
      apply le_n_S.
      apply IH1.
      apply tail_of_subseq_is_subseq in H1.
      split; assumption.
    + apply le_S.
      apply IH1.
      split; assumption.
  - unfold longest.
    destruct (PeanoNat.Nat.leb_spec0 
      (length (lcs_rec l1' (x2 :: l2')))
      (length (lcs_rec (x1 :: l1') l2'))).
    + destruct H as [Hl Hr].
      inversion Hl; subst; clear Hl; inversion Hr; clear Hr; subst.
      * exfalso. intuition.
      * apply IH2.
        split.
        -- apply subseq_take.
           assumption.
        -- assumption.
      * eapply PeanoNat.Nat.le_trans.
        2: exact l.
        apply IH1.
        split. assumption.
        apply subseq_take.
        assumption.
      * apply IH2.
        split.
        -- apply subseq_skip.
           assumption.
        -- assumption.
    + destruct H as [Hl Hr].
      apply PeanoNat.Nat.lt_nge in n0.
      inversion Hl; subst; clear Hl; inversion Hr; clear Hr; subst.
      * exfalso. intuition.
      * apply PeanoNat.Nat.lt_le_incl in n0.
        eapply PeanoNat.Nat.le_trans.
        2: exact n0.
        apply IH2.
        split.
        -- apply subseq_take.
           assumption.
        -- assumption.
      * apply IH1.
        split. assumption.
        apply subseq_take.
        assumption.
      * apply IH1.
        split. assumption.
        apply subseq_skip.
        assumption.
Qed.

Fixpoint lcs_rec_with_counter (l1 l2 : list T) : (list T) * nat :=
match l1 with
| [] => pair [] 1
| x1 :: l1' => (fix f l2 := match l2 with
  | [] => pair [] 1
  | x2 :: l2' => if (T_eq x1 x2) then
      let (c, n) := lcs_rec_with_counter l1' l2' in
      pair (x1 :: c) (n + 1)
    else
      let (c1, n1) := lcs_rec_with_counter l1' l2 in
      let (c2, n2) := f l2' in
      pair (longest c1 c2) (n1 + n2 + 1)
  end) l2
end.

Fixpoint diff_rec (l1 l2 : list T) : diff :=
match l1 with
| [] => List.map (fun x => pair only_right x) l2
| x1 :: l1' => (fix f l2 := match l2 with
  | [] => List.map (fun x => pair only_left x) l1
  | x2 :: l2' => if (T_eq x1 x2) then
      pair both x1 :: diff_rec l1' l2'
    else
      let d1 := diff_rec l1' l2 in
      let d2 := f l2' in
      if length (extract_common d1) <=? length (extract_common d2) then
        pair only_right x2 :: d2
      else
        pair only_left x1 :: d1
  end) l2
end.

Lemma diff_rec_nil_l : forall l,
  diff_rec [] l = List.map (fun x => pair only_right x) l.
Proof.
  reflexivity.
Qed.

Lemma diff_rec_l_nil : forall l,
  diff_rec l [] = List.map (fun x => pair only_left x) l.
Proof.
  destruct l; reflexivity.
Qed.

Lemma diff_rec_cons_cons : forall x1 l1' x2 l2',
  diff_rec (x1 :: l1') (x2 :: l2') =
    if (T_eq x1 x2) then
        pair both x1 :: diff_rec l1' l2'
      else
        let d1 := diff_rec l1' (x2 :: l2') in
        let d2 := diff_rec (x1 :: l1') l2' in
        if length (extract_common d1) <=? length (extract_common d2) then
          pair only_right x2 :: d2
        else
          pair only_left x1 :: d1.
Proof.
  reflexivity.
Qed.

Opaque diff_rec.

Theorem diff_rec_is_pseudo_diff : forall l1 l2,
  is_pseudo_diff (diff_rec l1 l2) l1 l2.
Proof.
  induction l1 as [|x1 l1' IH1].
  {
    intros.
    rewrite diff_rec_nil_l.
    induction l2 as [|x2 l2' IH2].
    - cbn.
      split; reflexivity.
    - cbn.
      split.
      + cbn.
        destruct IH2 as [IH2 _].
        unfold extract_left in IH2.
        assumption.
      + cbn.
        destruct IH2 as [_ IH2].
        unfold extract_right in IH2.
        rewrite IH2.
        reflexivity.
  }
  induction l2 as [|x2 l2' IH2].
  {
    rewrite diff_rec_l_nil.
    cbn.
    split.
    - destruct (IH1 []) as [IH _].
      cbn.
      unfold extract_left in IH.
      rewrite diff_rec_l_nil in IH.
      rewrite IH.
      reflexivity.
    - destruct (IH1 []) as [_ IH].
      cbn.
      rewrite diff_rec_l_nil in IH.
      exact IH.
  }
  rewrite diff_rec_cons_cons.
  destruct (T_eq x1 x2).
  - split.
    + cbn.
      destruct (IH1 l2') as [IH _].
      unfold extract_left in IH.
      rewrite IH.
      reflexivity.
    + cbn.
      destruct (IH1 l2') as [_ IH].
      unfold extract_right in IH.
      rewrite IH.
      subst x2.
      reflexivity.
  - cbn.
    destruct (length (extract_common (diff_rec l1' (x2 :: l2'))) <=?
      length (extract_common (diff_rec (x1 :: l1') l2'))).
    + split.
      * destruct IH2 as [IH2 _].
        unfold extract_left in IH2.
        cbn.
        exact IH2.
      * cbn.
        destruct IH2 as [_ IH2].
        unfold extract_right in IH2.
        rewrite IH2.
        reflexivity.
    + split.
      * cbn.
        destruct (IH1 (x2 :: l2')) as [IH _].
        unfold extract_left in IH.
        rewrite IH.
        reflexivity.
      * cbn.
        destruct (IH1 (x2 :: l2')) as [_ IH].
        unfold extract_right in IH.
        exact IH.
Qed.

Definition n1 (d : diff) : nat :=
  length (filter (fun '(t, x) => match t with
  | only_left => true
  | _ => false
  end) d).

Definition n2 (d : diff) : nat :=
  length (filter (fun '(t, x) => match t with
  | only_right => true
  | _ => false
  end) d).

Definition n3 (d : diff) : nat :=
  length (filter (fun '(t, x) => match t with
  | both => true
  | _ => false
  end) d).

Theorem n1_app : forall d1 d2, n1 (d1 ++ d2) = n1 d1 + n1 d2.
Proof.
  intros.
  unfold n1.
  rewrite filter_app.
  apply length_app.
Qed.

Theorem n2_app : forall d1 d2, n2 (d1 ++ d2) = n2 d1 + n2 d2.
Proof.
  intros.
  unfold n2.
  rewrite filter_app.
  apply length_app.
Qed.

Theorem n3_app : forall d1 d2, n3 (d1 ++ d2) = n3 d1 + n3 d2.
Proof.
  intros.
  unfold n3.
  rewrite filter_app.
  apply length_app.
Qed.

Theorem length_sum : forall d,
  length d = n1 d + n2 d + n3 d.
Proof.
  induction d as [| [t x] d' IH].
  1: reflexivity.
  unfold n1,n2,n3 in *.
  destruct t; cbn; lia.
Qed.

Theorem length_sum_left : forall d,
  length (extract_left d) = n1 d + n3 d.
Proof.
  induction d as [| [t x] d' IH].
  1: reflexivity.
  unfold extract_left,n1,n3 in *.
  destruct t; cbn in *; lia.
Qed.

Theorem length_sum_right : forall d,
  length (extract_right d) = n2 d + n3 d.
Proof.
  induction d as [| [t x] d' IH].
  1: reflexivity.
  unfold extract_right,n2,n3 in *.
  destruct t; cbn in *; lia.
Qed.

Definition cost (d : diff) : nat := n1 d + n2 d.

Theorem cost_app : forall a b,
  cost (a ++ b) = cost a + cost b.
Proof.
  intros.
  unfold cost.
  rewrite n1_app,n2_app.
  lia.
Qed.

(* It only makes sense to compare reach d1 with reach d2 if d1 and d2 are on the
   same diagonal. *)
Definition reach (d : diff) : nat := n1 d + n3 d.

Theorem reach_app : forall a b,
  reach (a ++ b) = reach a + reach b.
Proof.
  intros.
  unfold reach.
  rewrite n1_app,n3_app.
  lia.
Qed.

Parameter (l1 l2 : list T).

Definition diagonal (d : diff) : nat :=
  n1 d + length l2 - n2 d.

Definition strip_prefix (p l : list T) : list T :=
  skipn (length p) l.

Definition is_prefix (p l : list T) : Prop :=
  p = firstn (length p) l.

Theorem is_prefix_trans : forall a b c,
  is_prefix a b ->
  is_prefix b c ->
  is_prefix a c.
Proof.
  intros a b c Hab Hbc.
  unfold is_prefix in *.
  rewrite Hab at 1.
  rewrite Hbc.
  rewrite firstn_firstn.
  replace (min (length a) (length b)) with (length a).
  1: reflexivity.
  rewrite Hab at 1.
  apply length_firstn.
Qed.

Theorem is_prefix_app : forall a b,
  is_prefix a (a ++ b).
Proof.
  intros.
  unfold is_prefix.
  rewrite firstn_app.
  rewrite firstn_all.
  rewrite Nat.sub_diag.
  cbn.
  symmetry.
  apply app_nil_r.
Qed.

Theorem is_prefix_app2 : forall a b c,
  is_prefix (a ++ b) c ->
  is_prefix a c.
Proof.
  induction a as [| x a' IH ]; intros b c H.
  {
    unfold is_prefix.
    reflexivity.
  }
  unfold is_prefix in *.
  cbn in H.
  destruct c as [| cx c' ].
  1: inversion H.
  cbn.
  inversion H.
  subst cx.
  apply f_equal.
  apply (IH b).
  assumption.
Qed.

Fixpoint longest_common_prefix (s1 s2 : list T) : list T := match s1, s2 with
| x1 :: s1', x2 :: s2' =>
    if T_eq x1 x2 then x1 :: (longest_common_prefix s1' s2') else []
| _, _ => []
end.

Theorem lcp_prefix : forall s1 s2,
  is_prefix (longest_common_prefix s1 s2) s1 /\
  is_prefix (longest_common_prefix s1 s2) s2.
Proof.
  induction s1 as [| x1 s1' IH ].
  {
    intros.
    split; reflexivity.
  }
  unfold is_prefix.
  intros.
  destruct s2 as [| x2 s2' ].
  1: split; reflexivity.
  cbn.
  destruct (T_eq x1 x2).
  2: split; reflexivity.
  subst x2.
  rename x1 into x.
  cbn.
  unfold is_prefix in IH.
  destruct (IH s2').
  rewrite <- H.
  rewrite <- H0.
  split; reflexivity.
Qed.

Theorem lcp_skipn : forall s1 s2 n,
  is_prefix (longest_common_prefix s1 s2) (firstn n s1) \/
  longest_common_prefix s1 s2 =
  (firstn n s1) ++ longest_common_prefix (skipn n s1) (skipn n s2).
Proof.
  induction s1 as [| x1 s1' IH ].
  {
    cbn.
    left.
    unfold is_prefix.
    rewrite firstn_nil.
    rewrite firstn_nil.
    reflexivity.
  }
  intros.
  destruct s2 as [| x2 s2' ].
  {
    left.
    unfold is_prefix.
    reflexivity.
  }
  cbn.
  destruct (T_eq x1 x2).
  - subst x2.
    rename x1 into x.
    destruct n as [| n' ].
    {
      cbn.
      destruct (T_eq x x).
      2: intuition.
      right.
      reflexivity.
    }
    cbn.
    destruct (IH s2' n').
    + left.
      unfold is_prefix.
      unfold is_prefix in H.
      rewrite H at 1.
      reflexivity.
    + right.
      rewrite <- H.
      reflexivity.
  - left.
    unfold is_prefix.
    reflexivity.
Qed.

Theorem lcp_nondecreasing : forall s1 s2 n,
  length (longest_common_prefix s1 s2) <=
  n + length (longest_common_prefix (skipn n s1) (skipn n s2)).
Proof.
  intros.
  destruct (lcp_skipn s1 s2 n).
  - unfold is_prefix in H.
    rewrite H.
    rewrite length_firstn.
    rewrite length_firstn.
    lia.
  - rewrite H.
    rewrite length_app.
    rewrite length_firstn.
    lia.
Qed.

Theorem app_prefix : forall p1 p2 l,
  is_prefix p1 l ->
  is_prefix p2 (strip_prefix p1 l) ->
  is_prefix (p1 ++ p2) l.
Proof.
  intros.
  unfold is_prefix.
  rewrite length_app.
  unfold is_prefix in H0.
  rewrite <- (firstn_skipn (length p1) l).
  unfold is_prefix in H.
  rewrite <- H.
  rewrite firstn_app_2.
  apply f_equal.
  assumption.
Qed.

Definition is_path (d : diff) : Prop :=
  is_prefix (extract_left d) l1 /\
  is_prefix (extract_right d) l2.

Theorem is_path_app : forall a b,
  is_path (a ++ b) ->
  is_path a.
Proof.
  intros.
  unfold is_path in *.
  rewrite extract_left_app,extract_right_app in H.
  destruct H as [Hl Hr].
  apply is_prefix_app2 in Hl.
  apply is_prefix_app2 in Hr.
  auto.
Qed.

Definition is_best_at_cost_on_diag (d : diff) : Prop :=
  is_path d /\
  forall (d0 : diff),
    (is_path d0 /\
     cost d0 = cost d /\
     diagonal d0 = diagonal d) ->
    reach d0 <= reach d.

Lemma myers_lemma1 : forall d,
  is_path d ->
  exists k, k <= cost d /\ diagonal d = length l2 + 2 * k - cost d.
Proof. (** HIDE *)
  intros.
  exists (n1 d).
  split.
  - unfold cost.
    assert (E := length_sum d).
    lia.
  - unfold diagonal,cost.
    assert (L1 := length_sum d).
    assert (L2 : n2 d <= length l2).
    {
      assert (L0 := length_sum_right d).
      destruct H.
      unfold is_prefix in H0.
      rewrite H0 in L0.
      rewrite length_firstn in L0.
      lia.
    }
    lia.
Qed.

Definition available_lcp (d : diff) := longest_common_prefix
  (strip_prefix (extract_left d) l1)
  (strip_prefix (extract_right d) l2).

Definition follow_diagonal (d : diff) : diff :=
  d ++ map (fun x => (both, x)) (available_lcp d).

Theorem follow_diagonal_extract : forall d,
  extract_left (follow_diagonal d) = extract_left d ++ available_lcp d /\
  extract_right (follow_diagonal d) = extract_right d ++ available_lcp d.
Proof.
  intros.
  split;
  unfold follow_diagonal;
  [rewrite extract_left_app | rewrite extract_right_app ];
  apply f_equal;
  [unfold extract_left | unfold extract_right];
  rewrite filter_map_swap;
  rewrite filter_true;
  rewrite map_map;
  cbn;
  rewrite map_id;
  reflexivity.
Qed.

Theorem follow_diagonal_path : forall d,
  is_path d -> is_path (follow_diagonal d).
Proof.
  intros.
  unfold is_path.
  destruct (follow_diagonal_extract d).
  rewrite H0.
  rewrite H1.
  unfold available_lcp.
  split;
  apply app_prefix;
  destruct H;
  try assumption;
  apply lcp_prefix.
Qed.

Theorem follow_diagonal_eqs : forall d,
  n1 (follow_diagonal d) = n1 d /\
  n2 (follow_diagonal d) = n2 d.
Proof.
  intros.
  unfold follow_diagonal.
  rewrite n1_app,n2_app.
  rewrite (plus_n_O (n1 d)) at 2.
  rewrite (plus_n_O (n2 d)) at 2.
  split; apply Nat.add_cancel_l;
  unfold n1,n2;
  rewrite filter_map_swap,filter_false;
  reflexivity.
Qed.

Definition follow_diagonal_n1 d := proj1 (follow_diagonal_eqs d).
Definition follow_diagonal_n2 d := proj2 (follow_diagonal_eqs d).

Lemma path_not_greater_than_l2 : forall d,
  is_path d -> n2 d <= length l2.
Proof.
  intros d [_ H].
  unfold is_prefix in H.
  apply (f_equal (@length T)) in H.
  rewrite length_sum_right in H.
  rewrite length_firstn in H.
  lia.
Qed.

Theorem follow_diagonal_diag :
  forall d, diagonal (follow_diagonal d) = diagonal d.
Proof.
  intros; unfold follow_diagonal.
  unfold diagonal.
  rewrite n1_app,n2_app.
  unfold n1 at 2.
  unfold n2 at 2.
  repeat rewrite filter_map_swap,filter_false.
  cbn.
  lia.
Qed.

Theorem follow_diagonal_cost :
  forall d, cost (follow_diagonal d) = cost d.
Proof.
  intros.
  unfold cost.
  unfold follow_diagonal.
  rewrite n1_app,n2_app.
  unfold n1 at 2.
  unfold n2 at 2.
  repeat rewrite filter_map_swap,filter_false.
  cbn.
  lia.
Qed.

Theorem same_diagonal_strip : forall da db,
  is_path da -> is_path db ->
  diagonal da = diagonal db ->
  reach da <= reach db ->
  let n := n1 db + n3 db - n1 da - n3 da in
    strip_prefix (extract_left db) l1 =
    skipn n (strip_prefix (extract_left da) l1)
  /\
    strip_prefix (extract_right db) l2 =
    skipn n (strip_prefix (extract_right da) l2).
Proof.
  intros da db Hpa Hpb Hd Hr.
  unfold strip_prefix.
  unfold reach in Hr.
  repeat rewrite length_sum_left.
  repeat rewrite length_sum_right.
  repeat rewrite skipn_skipn.
  split.
  1: apply f_equal with (f := fun x => skipn x l1).
  2: apply f_equal with (f := fun x => skipn x l2).
  all: unfold diagonal in Hd;
  assert (La := path_not_greater_than_l2 da Hpa);
  assert (Lb := path_not_greater_than_l2 db Hpb);
  repeat rewrite length_sum in Hr; lia.
Qed.

Theorem follow_diagonal_reach : forall d,
  reach d <= reach (follow_diagonal d).
Proof.
  intros.
  unfold reach.
  unfold follow_diagonal.
  rewrite n1_app,n3_app.
  lia.
Qed.

Theorem follow_diagonal_nondecreasing_reach : forall da db,
  is_path da -> is_path db ->
  diagonal da = diagonal db ->
  reach da <= reach db ->
  reach (follow_diagonal da) <= reach (follow_diagonal db).
Proof.
  unfold reach.
  intros da db Hpa Hpb Hd Hr.
  assert (E := same_diagonal_strip da db Hpa Hpb Hd Hr).
  unfold follow_diagonal,available_lcp.
  repeat rewrite (proj1 E).
  repeat rewrite (proj2 E).
  repeat rewrite n1_app.
  repeat rewrite n3_app.
  unfold n1 at 2 4.
  repeat rewrite filter_map_swap.
  repeat rewrite filter_false.
  cbn.
  repeat rewrite Nat.add_0_r.
  unfold n3 at 2 4.
  repeat rewrite filter_map_swap.
  repeat rewrite filter_true.
  repeat rewrite length_map.
  repeat rewrite Nat.add_assoc.
  assert (LCP := lcp_nondecreasing
    (strip_prefix (extract_left da) l1)
    (strip_prefix (extract_right da) l2)
    (n1 db + n3 db - n1 da - n3 da)
  ).
  lia.
Qed.

Definition take_left_and_advance (d : diff) : option diff :=
  match strip_prefix (extract_left d) l1 with
  | [] => None
  | x1 :: l1' => Some (follow_diagonal (d ++ [(only_left, x1)]))
  end.

Theorem tlaa_path : forall d,
  is_path d ->
  (exists x s, strip_prefix (extract_left d) l1 = x :: s) ->
  exists nd, is_path nd /\ take_left_and_advance d = Some (nd).
Proof.
  intros d Hp [x [s E]].
  destruct (strip_prefix (extract_left d) l1) eqn:Heq.
  1: discriminate.
  unfold take_left_and_advance.
  exists (follow_diagonal (d ++ [(only_left, x)])).
  inversion E; subst.
  clear E.
  split.
  - apply follow_diagonal_path.
    unfold is_path.
    rewrite extract_left_app,extract_right_app.
    cbn.
    rewrite app_nil_r.
    split.
    2: exact (proj2 Hp).
    unfold is_prefix.
    apply app_prefix.
    1: exact (proj1 Hp).
    unfold is_prefix.
    rewrite Heq.
    reflexivity.
  - rewrite Heq.
    reflexivity.
Qed.

Theorem tlaa_nondecreasing : forall da db,
  is_path da -> is_path db ->
  (exists xa sa, strip_prefix (extract_left da) l1 = xa :: sa) ->
  (exists xb sb, strip_prefix (extract_left db) l1 = xb :: sb) ->
  diagonal da = diagonal db ->
  reach da <= reach db ->
  exists ea eb,
  take_left_and_advance da = Some ea /\
  take_left_and_advance db = Some eb /\
  reach ea <= reach eb.
Proof.
  intros da db Hpa Hpb [xa [sa Ea]] [xb [sb Eb]] Hd Hr.
  exists (follow_diagonal (da ++ [(only_left, xa)])).
  exists (follow_diagonal (db ++ [(only_left, xb)])).
  repeat split.
  - unfold take_left_and_advance.
    rewrite Ea.
    reflexivity.
  - unfold take_left_and_advance.
    rewrite Eb.
    reflexivity.
  - apply follow_diagonal_nondecreasing_reach.
    3,4: shelve.
    all: split;
    try rewrite extract_left_app;
    try rewrite extract_right_app;
    apply app_prefix.
    all: destruct Hpa; destruct Hpb; try assumption.
    1: rewrite Ea.
    3: rewrite Eb.
    all: unfold is_prefix; reflexivity.
    Unshelve.
    + unfold diagonal.
      repeat rewrite n1_app.
      repeat rewrite n2_app.
      unfold diagonal in Hd.
      cbn.
      repeat rewrite Nat.add_0_r.
      assert (La := path_not_greater_than_l2 da Hpa).
      assert (Lb := path_not_greater_than_l2 db Hpb).
      lia.
    + unfold reach.
      repeat rewrite n1_app,n3_app.
      cbn.
      repeat rewrite Nat.add_0_r.
      unfold reach in Hr.
      lia.
Qed.

Definition take_right_and_advance (d : diff) : option diff :=
  match skipn (length (extract_right d)) l1 with
  | [] => None
  | x1 :: l1' => Some (follow_diagonal (d ++ [(only_right, x1)]))
  end.

Theorem decomposition : forall d,
  is_path d ->
  0 < cost d ->
  exists d0 x l,
    is_path d0 /\
    Forall (fun '(t, _) => t = both) l /\
    d = d0 ++ x :: l /\
    (fst x = only_left \/ fst x = only_right).
Proof.
  induction d as [| [t y] d' ] using rev_ind; intros Hp Hc.
  {
    cbn in Hc.
    lia.
  }
  destruct t.
  2,3: shelve.
  unfold cost in Hc.
  rewrite n1_app,n2_app in Hc.
  cbn in Hc.
  repeat rewrite Nat.add_0_r in Hc.
  assert (Hp' : is_path d').
  {
    clear - Hp.
    unfold is_path in *.
    split.
    all: eapply is_prefix_trans.
    2: exact (proj1 Hp).
    3: exact (proj2 Hp).
    1: rewrite extract_left_app.
    2: rewrite extract_right_app.
    all: apply is_prefix_app.
  }
  specialize (IHd' Hp' Hc). clear Hc Hp Hp'.
  destruct IHd' as [d0 [x [l [Hp [Ha [Hd Ho]]]]]].
  exists d0.
  exists x.
  exists (l ++ [(both, y)]).
  split. assumption.
  repeat split.
  - apply Forall_app.
    split.
    + exact Ha.
    + apply Forall_cons. reflexivity.
      apply Forall_nil.
  - rewrite Hd.
    rewrite <- app_assoc.
    cbn.
    reflexivity.
  - exact Ho.
  Unshelve.
  all: exists d'.
  1: exists (only_left, y).
  2: exists (only_right, y).
  all: exists []; split.
  2,4: shelve.
  all: clear - Hp;
  apply is_path_app in Hp;
  exact Hp.

  Unshelve.
  all: repeat split.
  1,3: apply Forall_nil.
  all: auto.
Qed.

Lemma filter_cons : forall A (f : A -> bool) (x : A) (l : list A),
  filter f (x :: l) = if f x then x :: filter f l else filter f l.
Proof.
  reflexivity.
Qed.

Lemma rightmost_diag : forall d,
  diagonal d = length l2 + cost d ->
  is_best_at_cost_on_diag d ->
  (exists x s, strip_prefix (extract_left d) l1 = x :: s) ->
  exists nd,
    take_left_and_advance d = Some nd /\
    is_best_at_cost_on_diag nd.
Proof.
  intros d Hd Ho [x [s E]].
  exists (follow_diagonal (d ++ [(only_left, x)])).
  split.
  {
    unfold take_left_and_advance.
    rewrite E.
    reflexivity.
  }
  unfold is_best_at_cost_on_diag.
  split.
  {
    apply follow_diagonal_path.
    unfold is_path.
    rewrite extract_left_app,extract_right_app.
    split; apply app_prefix.
    3: exact (proj2 (proj1 Ho)).
    1: exact (proj1 (proj1 Ho)).
    all: cbn.
    1: rewrite E.
    all: unfold is_prefix;
    reflexivity.
  }
  intros d0 [Hp0 [Hc0 Hd0]].
  assert (Decomp := decomposition d0).
  assert (Hdec : 0 < cost d0).
  {
    unfold follow_diagonal,cost in Hc0 |- *.
    repeat rewrite n1_app,n2_app in Hc0.
    cbn in Hc0.
    lia.
  }
  specialize (Decomp Hp0 Hdec).
  clear Hdec.
  destruct Decomp as [d0' [[t0 x0] [l0 (Hp0' & Ha & Happ & Hor)]]].

  assert (Hns : n1 l0 = 0 /\ n2 l0 = 0).
  {
    unfold n1,n2.
    split;
    rewrite filter_ext_in with (g := fun _ => false).
    1,3: rewrite filter_false; reflexivity.
    all: assert (Ht := proj1 (Forall_forall (fun '(t, _) => t = both) l0));
    specialize (Ht Ha);
    cbn in Ht;
    intros; specialize (Ht a H);
    destruct a;
    subst p;
    reflexivity.
  }

  assert (Hcb : cost d0' = cost d).
  {
    rewrite Happ in Hc0.
    rewrite follow_diagonal_cost in Hc0.
    repeat rewrite cost_app in Hc0.
    cbn in Hc0.
    destruct Hor;
    cbn in H;
    subst t0;
    cbn in Hc0;
    fold (n1 l0) in Hc0;
    fold (n2 l0) in Hc0;
    rewrite (proj1 Hns),(proj2 Hns) in Hc0;
    lia.
  }

  destruct Hor as [Hor | Hor].
  1: shelve.
  exfalso.
  cbn in Hor.
  subst t0.
  destruct Ho as [Hp Ho].
  subst d0.
  apply path_not_greater_than_l2 in Hp0.
  rewrite n2_app in Hp0.
  cbn in Hp0.
  fold (n2 l0) in Hp0.
  rewrite (proj2 Hns) in Hp0.
  rewrite follow_diagonal_diag in Hd0.
  unfold diagonal in Hd0.
  repeat rewrite n1_app,n2_app in Hd0.
  cbn in Hd0.
  fold (n1 l0) in Hd0.
  fold (n2 l0) in Hd0.
  rewrite (proj1 Hns),(proj2 Hns) in Hd0.
  
  assert (diagonal d0' = diagonal d + 2).
  {
    unfold diagonal.
    assert (H2d := path_not_greater_than_l2 d Hp).
    lia.
  }

  assert (diagonal d0' <= diagonal d + 1).
  {
    assert (M := myers_lemma1 d0' Hp0').
    destruct M as [k M].
    rewrite Hcb in M.
    lia.
  }
  lia.

  Unshelve.
  rewrite follow_diagonal_diag in Hd0.
  unfold is_best_at_cost_on_diag in Ho.
  assert (H0 := proj2 Ho d0').
  assert (Hle : reach d0' <= reach d).
  {
    apply H0.
    split. 2: split.
    - clear - Hp0 Happ.
      rewrite Happ in Hp0.
      clear Happ.
      unfold is_path,is_prefix in *.
      split.
      1: destruct Hp0 as [H _].
      2: destruct Hp0 as [_ H].
      1: repeat rewrite extract_left_app in H.
      2: repeat rewrite extract_right_app in H.
      all: rewrite length_app in H.
      1: apply f_equal with (f := firstn (length (extract_left d0'))) in H.
      2: apply f_equal with (f := firstn (length (extract_right d0'))) in H.
      all: rewrite firstn_app in H;
      rewrite Nat.sub_diag in H;
      rewrite firstn_0 in H;
      rewrite app_nil_r in H;
      rewrite firstn_all in H;
      rewrite H at 1;
      rewrite firstn_firstn;
      rewrite min_l;
      try reflexivity;
      lia.
    - assert (G := Hc0).
      rewrite Happ in Hc0.
      unfold follow_diagonal,cost in Hc0.
      repeat rewrite n1_app,n2_app in Hc0.
      unfold n1 at 5 in Hc0.
      unfold n2 at 5 in Hc0.
      repeat rewrite filter_map_swap,filter_false in Hc0.
      replace (n1 ((t0, x0) :: l0)) with 1 in Hc0.
      replace (n2 ((t0, x0) :: l0)) with 0 in Hc0.
      unfold cost.
      cbn in Hc0.
      lia.
      all: cbn in Hor;
      subst t0;
      cbn.
      fold (n2 l0).
      2: fold (n1 l0).
      1: rewrite (proj2 Hns).
      2: rewrite (proj1 Hns).
      all: reflexivity.

    - rewrite Happ in Hd0.
      clear - Hd0 Hns Hor.
      unfold diagonal in *.
      repeat rewrite n1_app,n2_app in Hd0.
      cbn in Hor.
      subst t0.
      cbn in Hd0.
      fold (n1 l0) in Hd0.
      fold (n2 l0) in Hd0.
      rewrite (proj1 Hns) in Hd0.
      rewrite (proj2 Hns) in Hd0.
      lia.
  }

  apply Nat.le_trans with (m := reach (follow_diagonal (d0' ++ [(t0, x0)]))).

  {
    rewrite Happ in Hp0 |- *.
    clear - Hp0 Ha.
    induction l0 using rev_ind.
    {
      unfold follow_diagonal.
      repeat rewrite reach_app.
      lia.
    }
    destruct x as [t1 x1].
    rewrite Forall_app in Ha.
    destruct Ha as [_ Ha].
    inversion Ha; subst.
    unfold follow_diagonal, available_lcp.
    unfold is_path in Hp0.
    unfold is_prefix in Hp0.
    fold ([(t0, x0)] ++ l0 ++ [(both, x1)]) in Hp0.
    repeat rewrite app_assoc in Hp0.
    rewrite extract_left_app,extract_right_app in Hp0.
    cbn in Hp0.
    destruct Hp0 as [Hl Hr].
    rewrite length_app in Hl,Hr.
    cbn in Hl,Hr.
    Check strip_prefix.
  }

  apply follow_diagonal_nondecreasing_reach.
  1: assumption.

  {
    unfold is_path.
    split.
    1: rewrite extract_left_app.
    2: rewrite extract_right_app.
    2: cbn.
    2: rewrite app_nil_r.
    2: exact (proj2 (proj1 Ho)).
    unfold is_prefix.
    rewrite length_app.
    cbn.
    clear - E Ho.
    unfold strip_prefix in E.
    rewrite <- firstn_skipn with (n := length (extract_left d)) (l := l1).
    assert (Ed := proj1 Ho).
    unfold is_path in Ed.
    unfold is_prefix in Ed.
    rewrite <- (proj1 Ed).
    rewrite firstn_app_2.
    apply f_equal.
    rewrite E.
    reflexivity.    
  }

  {
    exact Hd0.
  }

  {
    rewrite Happ.
    unfold reach.
    repeat rewrite n1_app,n3_app.
    destruct x0 as [t0 x0].
    cbn in Hor.
    subst t0.
    cbn.
    fold (n1 l0).
    fold (n3 l0).
    rewrite (proj1 Hns).
  }
Qed.
