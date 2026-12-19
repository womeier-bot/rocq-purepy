From PurePy Require Import Programs Correctness.
From Stdlib Require Import PrimString.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition at_word a i := runtime_call [] "prim_array_get" [none; VArray a; word i].

Definition after_write a i v j :=
  let! b := runtime_call [] "prim_array_set" [none; VArray a; word i; v] in
  runtime_call [] "prim_array_get" [none; b; word j].

Theorem read_written a i v :
  Uint63.ltb i (PArray.length a) = true -> after_write a i v i = Val v.
Proof.
  intro H. change (Val (PArray.get (PArray.set a (Uint63.of_Z (Uint63.to_Z i)) v)
      (Uint63.of_Z (Uint63.to_Z i))) = Val v).
  now rewrite Uint63.of_to_Z, PArray.get_set_same.
Qed.

Theorem read_other a i v j : i <> j -> after_write a i v j = at_word a j.
Proof.
  intro H. change (Val (PArray.get (PArray.set a (Uint63.of_Z (Uint63.to_Z i)) v)
      (Uint63.of_Z (Uint63.to_Z j))) = Val (PArray.get a (Uint63.of_Z (Uint63.to_Z j)))).
  now rewrite !Uint63.of_to_Z, PArray.get_set_other.
Qed.

Theorem read_default a i :
  Uint63.ltb i (PArray.length a) = false -> at_word a i = Val (PArray.default a).
Proof.
  intro H. change (Val (PArray.get a (Uint63.of_Z (Uint63.to_Z i))) = Val (PArray.default a)).
  now rewrite Uint63.of_to_Z, PArray.get_out_of_bounds.
Qed.

Definition call1 f e := here (ExprCall f ([e], [])).

Definition num n := here (ExprLiteral (LitInt n)).

Definition fn x := here (ExprVar x).

Definition box := here (ExprLiteral LitNone).

Definition array_ops := runtime_env [] [("prim_array_get", 3%nat); ("prim_array_set", 4%nat)].

Definition original := VArray (PArray.make (Uint63.of_Z 3) (vint 11)).

Definition write := call1 (call1 (call1 (call1 (fn "rt_prim_array_set") box)
                                (fn "a")) (num 1)) (num 22).

Definition read a i := call1 (call1 (call1 (fn "rt_prim_array_get") box) a) (num i).

Example persistent_array :
  eval_expr (("a", original) :: array_ops)
    (ExprTuple [read write 1; read (fn "a") 1; read write 3])
    (Val (VTuple [vint 22; vint 11; vint 11])).
Proof.
  apply run_correct. exists 64%nat. vm_compute. reflexivity.
Qed.

Example word_wrap : runtime_call [] "i63_add" [vint (2^63-1); vint 1] = Val (vint 0).
Proof.
  vm_compute. reflexivity.
Qed.

Example float_conversion :
  runtime_call [] "prim_f64_of_uint63" [vint 42] = Val (vfloat 42.0%float).
Proof.
  vm_compute. reflexivity.
Qed.

Example byte_at :
  run_expr 32 (runtime_env [] [("primstring_get", 2%nat)])
    (node (call1 (call1 (fn "rt_primstring_get")
      (here (ExprLiteral (LitBytes "abc"%pstring)))) (num 1))) = Some (Val (vint 98)).
Proof.
  vm_compute. reflexivity.
Qed.
