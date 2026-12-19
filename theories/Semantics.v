From PurePy Require Export Patterns.
From PurePy Require Export Primitives.
Open Scope list_scope.
Open Scope bool_scope.

Inductive completion :=
  | Assigns (delta : env)
  | Returns (v : value).

Definition outcome := (list value * result completion)%type.

Definition normal (delta : env) : outcome := ([], Val (Assigns delta)).

Definition returned v : outcome := ([], Val (Returns v)).

(* A rule describes the recursive premises it needs. Continuations choose
   later premises from earlier answers, including exceptional answers. *)
Inductive rule (A : Type) :=
  | Finish (a : A)
  | AskExpr (rho : env) (e : expr) (k : result value -> rule A)
  | Exec (rho : env) (s : stmt) (k : outcome -> rule A).

Arguments Finish {A} _.
Arguments AskExpr {A} _ _ _.
Arguments Exec {A} _ _ _.

Fixpoint then_rule {A B} (t : rule A) (f : A -> rule B) : rule B :=
  match t with
  | Finish a => f a
  | AskExpr rho e k => AskExpr rho e (fun r => then_rule (k r) f)
  | Exec rho s k => Exec rho s (fun r => then_rule (k r) f)
  end.

Definition attempt {A B} (t : rule (result A)) (f : A -> rule (result B)) :=
  then_rule t (fun r =>
    match r with
    | Val a => f a
    | Aborts k => Finish (Aborts k)
    | Stuck => Finish Stuck
    end).

Definition lift {A} (a : A) := Finish (Val a).

Definition fail {A} k : rule (result A) := Finish (Aborts k).

Notation "'let*' x ':=' r 'in' f" := (attempt r (fun x => f))
  (at level 200, x name, r at level 100, f at level 200).

Definition ask rho e := AskExpr rho (node e) (@Finish _).

Definition execute rho s := Exec rho (node s) (@Finish _).

Definition test rho e :=
  let* v := ask rho e in
  match v with
  | VLit (LitBool b) => lift b
  | _ => fail Excluded
  end.

Fixpoint traverse {A B} (f : A -> rule (result B)) (xs : list A) : rule (result (list B)) :=
  match xs with
  | [] => lift []
  | x :: rest => let* y := f x in let* ys := traverse f rest in lift (y :: ys)
  end.

Fixpoint qualifiers rho (qs : list (located qualifier)) : rule (result (list env)) :=
  match qs with
  | [] => lift [rho]
  | q :: rest =>
      match node q with
      | Guard e => let* b := test rho e in if b then qualifiers rho rest else lift []
      | Generator x e =>
          let* v := ask rho e in
          match iter v with
          | None => fail TypeError
          | Some vs =>
              let* groups := traverse (fun u => qualifiers ((x, u) :: rho) rest) vs in
              lift (List.concat groups)
          end
      end
  end.

Definition dict_of (entries : env) := VDict (fold_left put entries []).

Fixpoint dict_literal (xs : list (value * value)) : result env :=
  match xs with
  | [] => Val []
  | (VLit (LitString s), u) :: rest => let! ys := dict_literal rest in Val ((s, u) :: ys)
  | _ => Aborts Excluded
  end.

Fixpoint fill_keys (xs : list var) (kws : env) : result env :=
  match xs with
  | [] => Val []
  | x :: rest =>
      match lookup x kws with
      | None => Aborts TypeError
      | Some u => let! ys := fill_keys rest kws in Val ((x, u) :: ys)
      end
  end.

Definition construct c vs kws :=
  let xs := field_names c in let n := List.length vs in
  if Nat.eqb (n + List.length kws) (List.length xs) then
    let! tail := fill_keys (skipn n xs) kws in Val (VObject c (combine xs vs ++ tail))
  else Aborts TypeError.

Definition body_result (o : outcome) : result value :=
  match o with
  | ([], r) => let! c := r in
      match c with
      | Assigns _ => Val none
      | Returns v => Val v
      end
  | _ => Stuck
  end.

Definition apply_value f (vs : list value) : rule (result value) :=
  match f with
  | VPrim p => Finish (primitive p vs)
  | VRuntime symbol n cs held => Finish (runtime_apply symbol n cs held vs)
  | VLamClosure rho xs body =>
      if Nat.eqb (List.length xs) (List.length vs) then ask (combine xs vs ++ rho) body
      else fail TypeError
  | VDefClosure rho ds (Def _ _ params _ body) =>
      let xs := map fst params in
      if Nat.eqb (List.length xs) (List.length vs) then
        let locals := combine xs vs ++ unbound (assigns (node body)) ++ closures rho ds ++ rho in
        Exec locals (node body) (fun o => Finish (body_result o))
      else fail TypeError
  | _ => fail TypeError
  end.

Definition expr_rule rho e : rule (result value) :=
  match e with
  | ExprVar x => Finish (read_var rho x)
  | ExprLiteral (LitBytes s) => lift (VBytes s)
  | ExprLiteral l => lift (VLit l)
  | ExprLambda xs body => lift (VLamClosure rho xs body)
  | ExprUnOp op a => let* v := ask rho a in Finish (unary op v)
  | ExprBinOp op a b =>
      let* v := ask rho a in let* w := ask rho b in Finish (binary op v w)
  | ExprAnd a b => let* x := test rho a in if x then ask rho b else lift (vbool false)
  | ExprOr a b => let* x := test rho a in if x then lift (vbool true) else ask rho b
  | ExprCond a t b => let* x := test rho t in ask rho (if x then a else b)
  | ExprList es => let* vs := traverse (ask rho) es in lift (VList vs)
  | ExprTuple es => let* vs := traverse (ask rho) es in lift (VTuple vs)
  | ExprDict kvs =>
      let* pairs := traverse (fun kv =>
        let* k := ask rho (fst kv) in let* v := ask rho (snd kv) in lift (k, v)) kvs in
      let* items := Finish (dict_literal pairs) in lift (dict_of items)
  | ExprListComp body qs =>
      let* rows := qualifiers rho qs in
      let* vs := traverse (fun row => ask row body) rows in lift (VList vs)
  | ExprDictComp key body qs =>
      let* rows := qualifiers rho qs in
      let* items := traverse (fun row =>
        let* k := ask row key in
          match k with
          | VLit (LitString s) => let* v := ask row body in lift (s, v)
          | _ => fail Excluded
          end) rows in lift (dict_of items)
  | ExprAttribute a x => let* v := ask rho a in Finish (attribute v x)
  | ExprSubscript a i =>
      let* v := ask rho a in
        match v with
        | VClass _ => lift v (* type arguments erased after static checking *)
        | _ => let* k := ask rho i in Finish (getitem v k)
        end
  | ExprCall callee (es, kws) =>
      let* f := ask rho callee in
      match f with
      | VClass c =>
          let* vs := traverse (ask rho) es in
          let* ws := traverse (fun kv => ask rho (snd kv)) kws in
          Finish (construct c vs (combine (map fst kws) ws))
      | _ =>
          match kws with
          | [] => let* vs := traverse (ask rho) es in apply_value f vs
          | _ => Finish Stuck
          end
      end
  end.

Definition with_result {A} (t : rule (result A)) (f : A -> rule outcome) :=
  then_rule t (fun r =>
    match r with
    | Val a => f a
    | Aborts k => Finish ([], Aborts k)
    | Stuck => Finish ([], Stuck)
    end).

Definition sequence (t : rule outcome) (f : env -> rule outcome) :=
  then_rule t (fun o =>
    match o with
    | (us, Val (Assigns delta)) =>
        then_rule (f delta) (fun o' =>
          let '(vs, c) := o' in
          Finish (us ++ vs,
            match c with
            | Val (Assigns more) => Val (Assigns (more ++ delta))
            | _ => c
            end))
    | _ => Finish o
    end).

Fixpoint branches rho (bs : list (located expr * located stmt)) fallback :=
  match bs with
  | [] =>
      match fallback with
      | None => Finish (normal [])
      | Some s => execute rho s
      end
  | (e, s) :: rest => with_result (test rho e)
      (fun b => if b then execute rho s else branches rho rest fallback)
  end.

Definition stmt_rule rho s : rule outcome :=
  match s with
  | StmtPass | StmtDeclare _ _ => Finish (normal [])
  | StmtSeq a b => sequence (execute rho a) (fun delta => execute (delta ++ rho) b)
  | StmtAssign x _ e => with_result (ask rho e) (fun v => Finish (normal [(x, v)]))
  | StmtExpr e => with_result (ask rho e) (fun _ => Finish (normal []))
  | StmtPrint e => with_result (ask rho e) (fun v => Finish ([v], Val (Assigns [])))
  | StmtReturn None => Finish (returned none)
  | StmtReturn (Some e) => with_result (ask rho e) (fun v => Finish (returned v))
  | StmtMutualRegion ds => Finish (normal (closures rho ds))
  | StmtIf t a bs b => branches rho ((t, a) :: bs) b
  | StmtAssert e msg =>
      with_result (test rho e) (fun b => if b then Finish (normal []) else
        match msg with
        | None => Finish ([], Aborts (AssertionError None))
        | Some m => with_result (ask rho m) (fun v =>
            match v with
            | VLit (LitString w) => Finish ([], Aborts (AssertionError (Some w)))
            | _ => Finish ([], Aborts Excluded)
            end)
        end)
  | StmtMatch e cs =>
      with_result (ask rho e) (fun v =>
        with_result (Finish (dispatch rho v cs)) (fun ds =>
          sequence (Finish (normal (fst ds))) (fun delta => execute (delta ++ rho) (snd ds))))
  end.

(* Finite big-step derivations. No clock appears in the judgement. *)
Inductive derives : forall {A}, rule A -> A -> Prop :=
  | DFinish : forall A (a : A), derives (Finish a) a
  | DEval : forall A rho e (k : result value -> rule A) r a,
      derives (expr_rule rho e) r -> derives (k r) a -> derives (AskExpr rho e k) a
  | DExec : forall A rho s (k : outcome -> rule A) r a,
      derives (stmt_rule rho s) r -> derives (k r) a -> derives (Exec rho s k) a.

Definition eval_expr rho e := derives (expr_rule rho e).

Definition eval_stmt rho s := derives (stmt_rule rho s).

(* None is exhaustion, distinct from Stuck and every language exception. *)
Fixpoint run {A} (fuel : nat) (t : rule A) : option A :=
  match fuel with
  | O => None
  | S n =>
      match t with
      | Finish a => Some a
      | AskExpr rho e k =>
          match run n (expr_rule rho e) with
          | None => None
          | Some r => run n (k r)
          end
      | Exec rho s k =>
          match run n (stmt_rule rho s) with
          | None => None
          | Some r => run n (k r)
          end
      end
  end.

Definition run_expr fuel rho e := run fuel (expr_rule rho e).

Definition run_stmt fuel rho s := run fuel (stmt_rule rho s).
