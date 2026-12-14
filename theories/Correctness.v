From PurePy Require Export Semantics.
From Stdlib Require Import PeanoNat.
Open Scope nat_scope.

Theorem run_sound : forall fuel A (t : rule A) a,
  run fuel t = Some a -> derives t a.
Proof.
  induction fuel as [|n IH]; intros A t a H; [discriminate|].
  destruct t as [b|rho e k|rho s k]; cbn [run] in H.
  - injection H as ->.
    constructor.
  - destruct (run n (expr_rule rho e)) eqn:E; [|discriminate].
    eapply DEval; apply IH; eassumption.
  - destruct (run n (stmt_rule rho s)) eqn:E; [|discriminate].
    eapply DExec; apply IH; eassumption.
Qed.

Theorem run_complete A (t : rule A) a (H : derives t a) :
  exists n, forall m, n <= m -> run m t = Some a.
Proof.
  induction H as [A a|A rho e k r a _ [i Hi] _ [j Hj]|A rho s k r a _ [i Hi] _ [j Hj]].
  - exists 1.
    intros [|m] H; [inversion H|reflexivity].
  - exists (S (Nat.max i j)).
    intros [|m] H; [inversion H|].
    apply le_S_n in H.
    apply Nat.max_lub_iff in H as [L R].
    cbn [run].
    rewrite (Hi m L).
    apply Hj, R.
  - exists (S (Nat.max i j)).
    intros [|m] H; [inversion H|].
    apply le_S_n in H.
    apply Nat.max_lub_iff in H as [L R].
    cbn [run].
    rewrite (Hi m L).
    apply Hj, R.
Qed.

Theorem run_correct A (t : rule A) a :
  derives t a <-> exists fuel, run fuel t = Some a.
Proof.
  split.
  - intros H.
    destruct (run_complete _ _ _ H) as [n Hn].
    exists n.
    apply Hn, Nat.le_refl.
  - intros [n H].
    eapply run_sound; eauto.
Qed.

Theorem deterministic A (t : rule A) a b :
  derives t a -> derives t b -> a = b.
Proof.
  intros Ha Hb.
  destruct (run_complete _ _ _ Ha) as [i Hi], (run_complete _ _ _ Hb) as [j Hj].
  specialize (Hi _ (Nat.le_max_l i j)).
  specialize (Hj _ (Nat.le_max_r i j)).
  rewrite Hi in Hj.
  now injection Hj.
Qed.

Corollary eval_expr_deterministic rho e a b :
  eval_expr rho e a -> eval_expr rho e b -> a = b.
Proof. apply deterministic. Qed.

Corollary eval_stmt_deterministic rho s a b :
  eval_stmt rho s a -> eval_stmt rho s b -> a = b.
Proof. apply deterministic. Qed.
