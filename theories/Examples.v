From PurePy Require Import Programs Correctness.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

Definition num n := here (ExprLiteral (LitInt n)).

Definition text s := here (ExprLiteral (LitString s)).

Definition ref x := here (ExprVar x).

Definition bin op x y := here (ExprBinOp op x y).

Definition call x args := here (ExprCall (ref x) (args, [])).

Definition main_program s : program := [(Simple "__main__", ModuleBody [] (Stmt (here s)))].

(* purepy-spec v0.27.12, python-succeeds/agrees/dict_comp_guard.py *)
Definition len_k := call "len" [ref "k"].

Definition dict_guard := main_program
  (StmtSeq (here (StmtAssign "ks" (Some (TyExprList (TyExprPrim Str)))
                          (here (ExprList [text "a"; text "bb"; text "ccc"]))))
           (here (StmtPrint (here (ExprDictComp (ref "k") len_k
             [here (Generator "k" (ref "ks")); here (Guard (bin BOpGt len_k (num 1)))]))))).

Example dict_guard_runs :
  run_program 40 dict_guard [] =
  Some ([VDict [("bb", vint 2); ("ccc", vint 3)]], Aborts (SystemExit 0)).
Proof.
  vm_compute. reflexivity.
Qed.

(* python-succeeds/agrees/comp_over_tuple.py *)
Definition tuple_comp := main_program
  (StmtSeq (here (StmtAssign "t" (Some (TyExprTuple [TyExprPrim Int; TyExprPrim Str]))
                               (here (ExprTuple [num 1; text "a"]))))
    (here (StmtSeq (here (StmtAssign "ys"
      (Some (TyExprList (TyExprUnion (TyExprPrim Int) (TyExprPrim Str))))
      (here (ExprListComp (ref "x") [here (Generator "x" (ref "t"))]))))
      (here (StmtPrint (ref "ys")))))).

Example tuple_comp_derivation :
  eval_program tuple_comp [] ([VList [vint 1; vstr "a"]], Aborts (SystemExit 0)).
Proof.
  apply run_correct. exists 30%nat. vm_compute. reflexivity.
Qed.

Definition factorial :=
  Def "fac" [] [("n", TyExprPrim Int)] (TyExprPrim Int)
    (here (StmtIf (bin BOpEq (ref "n") (num 0)) (here (StmtReturn (Some (num 1)))) []
      (Some (here (StmtReturn (Some (bin BOpMul (ref "n")
          (call "fac" [bin BOpSub (ref "n") (num 1)])))))))).

Definition recursion := main_program (StmtSeq (here (StmtMutualRegion [here factorial]))
                                  (here (StmtPrint (call "fac" [num 5])))).

Example recursive_closure :
  run_program 100 recursion [] = Some ([vint 120], Aborts (SystemExit 0)).
Proof.
  vm_compute. reflexivity.
Qed.

Example recursion_needs_fuel : run_program 5 recursion [] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Definition class_example : program :=
  [(Simple "points", ModuleBody [] (TypeDefs
     [here (Dataclass "Point" [] None [("x", TyExprPrim Int); ("y", TyExprPrim Int)])]));
   (Simple "__main__", ModuleBody [here (FromImport (Simple "points") ["Point"])]
     (Stmt (here (StmtMatch
        (here (ExprCall (ref "Point") ([], [("y", num 2); ("x", num 1)])))
        [(here (PatConstr (Simple "Point") ([here (PatLiteral (LitInt 1))],
                                            [("y", here (PatVar "z"))])),
          here (StmtPrint (ref "z")));
         (here PatWildcard, here (StmtPrint (num 0)))]))))].

Example imported_pattern :
  run_program 40 class_example [] = Some ([vint 2], Aborts (SystemExit 0)).
Proof.
  vm_compute. reflexivity.
Qed.

Example exception_trace :
  run_stmt 20 [] (StmtSeq (here (StmtPrint (num 9)))
    (here (StmtAssert (here (ExprLiteral (LitBool false))) (Some (text "bad"))))) =
    Some ([vint 9], Aborts (AssertionError (Some "bad"))).
Proof.
  vm_compute. reflexivity.
Qed.

Example short_circuit :
  eval_expr [] (ExprOr (here (ExprLiteral (LitBool true))) (bin BOpDiv (num 1) (num 0)))
            (Val (vbool true)).
Proof.
  apply run_correct. exists 5%nat. reflexivity.
Qed.

Example negative_index :
  run_expr 10 [] (ExprSubscript (here (ExprList [num 2; num 7])) (num (-1))) =
  Some (Val (vint 7)).
Proof.
  vm_compute. reflexivity.
Qed.

Example floor_sign :
  run_expr 10 [] (node (bin BOpFloorDiv (num (-7)) (num 3))) = Some (Val (vint (-3))).
Proof.
  vm_compute. reflexivity.
Qed.

Example tie_even :
  run_expr 10 builtins (node (call "round" [here (ExprLiteral (LitFloat 2.5%float))])) =
  Some (Val (vint 2)).
Proof.
  vm_compute. reflexivity.
Qed.

Example lexical_capture :
  let f := VLamClosure [("x", vint 6)] ["y"] (bin BOpMul (ref "x") (ref "y")) in
  run_expr 10 [("x", vint 9); ("f", f)] (node (call "f" [num 7])) = Some (Val (vint 42)).
Proof.
  vm_compute. reflexivity.
Qed.
