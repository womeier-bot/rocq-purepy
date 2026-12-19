From PurePy Require Export Lexer.
From Stdlib Require Import Ascii.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Definition parser A := list token -> parsed (A * list token).

Definition ret {A} (a : A) : parser A := fun ts => Parsed (a, ts).

Definition next {A B} (p : parser A) (f : A -> parser B) : parser B :=
  fun ts => let? r := p ts in f (fst r) (snd r).

Notation "'take' x ':=' p 'in' f" := (next p (fun x => f))
  (at level 200, x name, p at level 100, f at level 200).

Definition front := hd (At (0, 0) "<eof>").

Definition peek : parser string := fun ts => ret (node (front ts)) ts.

Definition position : parser pos := fun ts => ret (pos_of _ (front ts)) ts.

Definition fail_at {A} msg : parser A :=
  fun ts => ParseError (pos_of _ (front ts)) msg.

Definition expect s : parser unit := fun ts =>
  if String.eqb (node (front ts)) s then Parsed (tt, tl ts)
  else fail_at ("expected " ++ s) ts.

Definition identifier : parser var := fun ts =>
  let x := node (front ts) in
  if begins letter x && negb (member_string x
    ["True"; "False"; "None"; "def"; "return"; "class"; "if"; "else"; "elif"; "and"; "or"; "not";
     "in"; "for"; "while"; "as"; "import"; "from"; "assert"; "lambda"; "pass"; "is"; "del"; "raise";
     "try"; "except"; "finally"; "with"; "yield"; "break"; "continue"; "global"; "nonlocal"; "async"; "await"])
  then Parsed (x, tl ts) else fail_at "expected identifier" ts.

Fixpoint separated {A} (fuel : nat) (p : parser A) stop : parser (list A) :=
  match fuel with
  | O => fail_at "unterminated sequence"
  | S n => fun ts =>
      if String.eqb (node (front ts)) stop then Parsed ([], tl ts) else
      (take a := p in take sep := peek in
       if String.eqb sep stop then take _ := expect stop in ret [a]
       else take _ := expect "," in take more := separated n p stop in ret (a :: more)) ts
  end.

Definition digits s :=
  fold_left (fun z c => (10*z + Z.of_nat (nat_of_ascii c - 48))%Z) (list_ascii_of_string s) 0%Z.

Definition numeric_literal s :=
  let '(whole, rest) := span digit s in
  if String.eqb rest "" then LitInt (digits whole) else
  let drop1 := fun x => substring 1 (length x) x in
  let '(fraction, ex) := if prefix "." rest then span digit (drop1 rest) else ("", rest) in
  let exponent := drop1 ex in
  let e := (if prefix "-" exponent then Z.opp (digits (drop1 exponent))
            else if prefix "+" exponent then digits (drop1 exponent) else digits exponent) in
  let power := Z.sub e (Z.of_nat (length fraction)) in
  let m := digits (whole ++ fraction) in
  if Z.eqb m 0 then LitFloat 0.0%float else
  if Z.ltb 309 power then LitFloat (PrimFloat.div 1.0%float 0.0%float) else
  if Z.ltb power (Z.opp (Z.of_nat (400 + length whole + length fraction))) then LitFloat 0.0%float else
  LitFloat (ratio_float (m * 10 ^ Z.max 0 power)%Z (10 ^ Z.max 0 (-power))%Z).

Definition literal (s : string) : option lit :=
  match s with
  | "True" => Some (LitBool true)
  | "False" => Some (LitBool false)
  | "None" => Some LitNone
  | _ =>
      if begins digit s then Some (numeric_literal s)
      else if begins (fun c => (nat_of_ascii c =? 34) || (nat_of_ascii c =? 39)) s
           then Some (LitString (substring 1 (length s - 2) s)) else None
  end.

Definition signed_literal : parser lit :=
  take x := peek in
  if String.eqb x "-" then
    take _ := expect "-" in take y := peek in
    match literal y with
    | Some (LitInt z) => take _ := expect y in ret (LitInt (Z.opp z))
    | Some (LitFloat f) => take _ := expect y in ret (LitFloat (PrimFloat.opp f))
    | _ => fail_at "expected number"
    end
  else
    match literal x with
    | Some l => take _ := expect x in ret l
    | _ => fail_at "expected literal"
    end.

Fixpoint dotted_tail n q : parser name :=
  match n with
  | O => fail_at "name too long"
  | S k => fun ts => if String.eqb (node (front ts)) "." then
      (take x := identifier in dotted_tail k (Qualified q x)) (tl ts) else Parsed (q, ts)
  end.

Definition qualified : parser name := fun ts =>
  (take x := identifier in dotted_tail (List.length ts) (Simple x)) ts.

Definition type_head q args :=
  match q, args with
  | Simple "object", [] => TyExprPrim Object
  | Simple "int", [] => TyExprPrim Int
  | Simple "bool", [] => TyExprPrim Bool
  | Simple "float", [] => TyExprPrim Float
  | Simple "str", [] => TyExprPrim Str
  | Simple "Sized", [] => TyExprPrim Sized
  | Simple "Never", [] => TyExprPrim Never
  | Simple "list", [t] => TyExprList t
  | Simple "tuple", ts => TyExprTuple ts
  | Simple "dict", [TyExprPrim Str; t] => TyExprDict t
  | _, _ => TyExprName q args
  end.

Definition type_atom n (sub : parser ty_expr) : parser ty_expr :=
  take x := peek in
  match x with
  | "None" => take _ := expect x in ret (TyExprPrim NoneType)
  | "(" => take _ := expect "(" in take _ := expect ")" in ret (TyExprTuple [])
  | "Callable" =>
      take _ := expect x in take _ := expect "[" in take _ := expect "[" in
      take args := separated n sub "]" in take _ := expect "," in
      take t := sub in take _ := expect "]" in ret (TyExprCallable args t)
  | "Literal" =>
      take _ := expect x in take _ := expect "[" in take l := signed_literal in
      take _ := expect "]" in ret (TyExprLiteral l)
  | _ => take q := qualified in take y := peek in
      if String.eqb y "[" then take _ := expect "[" in take args := separated n sub "]" in
        ret (type_head q args) else ret (type_head q [])
  end.

Fixpoint type_p n : parser ty_expr :=
  match n with
  | O => fail_at "invalid type"
  | S k => fun ts =>
      (take a := type_atom n (type_p k) in take x := peek in
       if String.eqb x "|" then take _ := expect x in take b := type_p k in ret (TyExprUnion a b)
       else ret a) ts
  end.

Definition annotation : parser ty_expr := fun ts => type_p (List.length ts) ts.

Definition parameter : parser (var * ty_expr) :=
  take x := identifier in take _ := expect ":" in take t := annotation in ret (x, t).

Definition type_params n : parser (list var) :=
  take x := peek in if String.eqb x "[" then take _ := expect x in separated n identifier "]"
                   else ret [].

Definition lexpr := located expr.

Definition arguments {A} n (sub : parser A) : parser (args A) :=
  let arg := fun ts =>
    if String.eqb (node (front (tl ts))) "=" then
      (take x := identifier in take _ := expect "=" in take a := sub in ret (Some x, a)) ts
    else (take a := sub in ret (None, a)) ts in
  take parts := separated n arg ")" in
  let fix split_args ps :=
    match ps with
    | [] => ret ([], [])
    | (k, a) :: rest =>
        take tail := split_args rest in
        match k with
        | None => ret (a :: fst tail, snd tail)
        | Some x =>
            match fst tail with
            | [] => ret ([], (x, a) :: snd tail)
            | _ => fail_at "positional argument after keyword"
            end
        end
    end in
  split_args parts.

Fixpoint quals n (sub : parser lexpr) : parser (list (located qualifier)) :=
  match n with
  | O => fail_at "invalid comprehension"
  | S k => fun ts =>
      let p := pos_of _ (front ts) in
      match node (front ts) with
      | "for" => (take x := identifier in take _ := expect "in" in take e := sub in
                  take qs := quals k sub in ret (At p (Generator x e) :: qs)) (tl ts)
      | "if" => (take e := sub in take qs := quals k sub in ret (At p (Guard e) :: qs)) (tl ts)
      | _ => Parsed ([], ts)
      end
  end.

Definition collection {A} n (item : parser A) stop (sub : parser lexpr)
    (many : list A -> expr) (comp : A -> list (located qualifier) -> expr) : parser expr :=
  take x := peek in
  if String.eqb x stop then take _ := expect stop in ret (many [])
  else take a := item in take sep := peek in
    if String.eqb sep "for" then
      take qs := quals n sub in take _ := expect stop in ret (comp a qs)
    else if String.eqb sep "," then
      take _ := expect "," in take rest := separated n item stop in ret (many (a :: rest))
    else take _ := expect stop in ret (many [a]).

Definition atom (n : nat) (sub plain : parser lexpr) : parser lexpr :=
  take p := position in take x := peek in
  match x with
  | "(" => take _ := expect "(" in take t := peek in
      if String.eqb t ")" then take _ := expect ")" in ret (At p (ExprTuple [])) else
      take first := sub in take delim := peek in
      if String.eqb delim "," then
        take _ := expect "," in take rest := separated n sub ")" in ret (At p (ExprTuple (first :: rest)))
      else take _ := expect ")" in ret first
  | "[" => take _ := expect "[" in
      take e := collection n sub "]" plain ExprList ExprListComp in ret (At p e)
  | "{" => take _ := expect "{" in
      let entry := take k := sub in take _ := expect ":" in take v := sub in ret (k, v) in
      take e := collection n entry "}" plain ExprDict (fun kv => ExprDictComp (fst kv) (snd kv)) in
      ret (At p e)
  | "lambda" => take _ := expect x in take xs := separated n identifier ":" in
      take body := sub in ret (At p (ExprLambda xs body))
  | _ =>
      match literal x with
      | Some l => take _ := expect x in ret (At p (ExprLiteral l))
      | None => take y := identifier in ret (At p (ExprVar y))
      end
  end.

Fixpoint postfix n (sub : parser lexpr) (a : lexpr) : parser lexpr :=
  match n with
  | O => fail_at "expression too deep"
  | S k => fun ts =>
      let loc := pos_of _ a in
      match node (front ts) with
      | "(" => (take xs := arguments (S k) sub in
                postfix k sub (At loc (ExprCall a xs))) (tl ts)
      | "[" => (take xs := separated (S k) sub "]" in
                match xs with
                | [] => fail_at "empty subscript"
                | [i] => postfix k sub (At loc (ExprSubscript a i))
                | _ => postfix k sub (At loc (ExprSubscript a (At loc (ExprTuple xs))))
                end) (tl ts)
      | "." => (take x := identifier in postfix k sub (At loc (ExprAttribute a x))) (tl ts)
      | _ => Parsed (a, ts)
      end
  end.

Definition binary_op s : option (nat * (lexpr -> lexpr -> expr)) :=
  match s with
  | "or" => Some (1, ExprOr)
  | "and" => Some (2, ExprAnd)
  | "==" => Some (4, ExprBinOp BOpEq)
  | "!=" => Some (4, ExprBinOp BOpNeq)
  | "<" => Some (4, ExprBinOp BOpLt)
  | ">" => Some (4, ExprBinOp BOpGt)
  | "<=" => Some (4, ExprBinOp BOpLeq)
  | ">=" => Some (4, ExprBinOp BOpGeq)
  | "in" => Some (4, ExprBinOp BOpIn)
  | "not" => Some (4, ExprBinOp BOpNotIn)
  | "|" => Some (5, ExprBinOp BOpBitOr)
  | "+" => Some (5, ExprBinOp BOpAdd)
  | "-" => Some (5, ExprBinOp BOpSub)
  | "*" => Some (6, ExprBinOp BOpMul)
  | "/" => Some (6, ExprBinOp BOpDiv)
  | "//" => Some (6, ExprBinOp BOpFloorDiv)
  | "%" => Some (6, ExprBinOp BOpMod)
  | "**" => Some (8, ExprBinOp BOpPow)
  | _ => None
  end.

(* Precedence climbing. Power associates to the right; comparisons cannot
   chain in the supported fragment. *)
Fixpoint infix_tail n (sub : nat -> parser lexpr) minimum (a : lexpr) : parser lexpr :=
  match n with
  | O => fail_at "expression too deep"
  | S k => fun ts =>
      match binary_op (node (front ts)) with
      | None => Parsed (a, ts)
      | Some (prec, op) =>
          if prec <? minimum then Parsed (a, ts) else
          (take _ := (if String.eqb (node (front ts)) "not" then expect "in" else ret tt) in
           take b := sub (if prec =? 8 then prec else S prec) in
           take after := peek in
           if (prec =? 4) &&
             match binary_op after with
             | Some (4, _) => true
             | _ => false
             end
           then fail_at "chained comparisons unsupported"
           else infix_tail k sub minimum (At (pos_of _ a) (op a b))) (tl ts)
      end
  end.

Fixpoint expression n minimum : parser lexpr :=
  match n with
  | O => fail_at "expression too deep"
  | S k => fun ts =>
      let sub := expression k in
      let unary := fun op level =>
        take b := sub level in ret (At (pos_of _ (front ts)) (ExprUnOp op b)) in
      let? a :=
        match node (front ts) with
        | "-" => unary UOpNeg 7 (tl ts)
        | "+" => unary UOpPos 7 (tl ts)
        | "not" => unary UOpNot 3 (tl ts)
        | _ => (take base := atom n (sub 0) (sub 1) in postfix n (sub 0) base) ts
        end in
      let? b := infix_tail n sub minimum (fst a) (snd a) in
      if (minimum =? 0) && String.eqb (node (front (snd b))) "if" then
        (take test := sub 1 in take _ := expect "else" in take no := sub 0 in
         ret (At (pos_of _ (fst b)) (ExprCond (fst b) test no))) (tl (snd b))
      else Parsed b
  end.

Definition expr_p : parser lexpr := fun ts => expression (S (List.length ts)) 0 ts.

Definition line_end := expect "<nl>".

Fixpoint comma_tail {A} n (sub : parser A) stop : parser (list A) :=
  match n with
  | O => fail_at "invalid tuple"
  | S k => fun ts =>
      if String.eqb (node (front ts)) "," then
      if String.eqb (node (front (tl ts))) stop then Parsed ([], tl ts)
      else (take a := sub in take rest := comma_tail k sub stop in ret (a :: rest)) (tl ts)
      else Parsed ([], ts)
  end.

Definition tuple_or {A} (sub : parser (located A)) stop (build : list (located A) -> A) :=
  take a := sub in take x := peek in
  if String.eqb x "," then fun ts =>
    (take xs := comma_tail (List.length ts) sub stop in
     ret (At (pos_of _ a) (build (a :: xs)))) ts
  else ret a.

Definition rhs := tuple_or expr_p "<nl>" ExprTuple.

Definition suite_start :=
  take _ := expect ":" in take _ := line_end in expect "<indent>".

Definition simple_statement : parser stmt :=
  take x := peek in
  match x with
  | "return" => take _ := expect x in take y := peek in
      if String.eqb y "<nl>" then ret (StmtReturn None)
      else take e := rhs in ret (StmtReturn (Some e))
  | "pass" => take _ := expect x in ret StmtPass
  | "print" => take _ := expect x in take _ := expect "(" in take e := expr_p in
               take _ := expect ")" in ret (StmtPrint e)
  | "assert" => take _ := expect x in take e := expr_p in take y := peek in
      if String.eqb y "," then take _ := expect "," in take m := expr_p in ret (StmtAssert e (Some m))
      else ret (StmtAssert e None)
  | _ => fun ts =>
      match node (front (tl ts)) with
      | ":" => (take y := identifier in take _ := expect ":" in take t := annotation in
          take z := peek in if String.eqb z "<nl>" then ret (StmtDeclare y t)
          else take _ := expect "=" in take e := rhs in ret (StmtAssign y (Some t) e)) ts
      | "=" => (take y := identifier in take _ := expect "=" in take e := rhs in
                ret (StmtAssign y None e)) ts
      | _ => (take e := expr_p in ret (StmtExpr e)) ts
      end
  end.

Definition pat_atom n (sub : parser (located pat)) : parser pat :=
  take x := peek in
  match x with
  | "[" => take _ := expect x in take ps := separated n sub "]" in ret (PatList ps)
  | "(" => take _ := expect x in take ps := separated n sub ")" in ret (PatTuple ps)
  | "{" =>
      let entry := take key := signed_literal in take _ := expect ":" in
        match key with
        | LitString s => take p := sub in ret (s, p)
        | _ => fail_at "expected string key"
        end in
      take _ := expect x in take ps := separated n entry "}" in ret (PatDict ps)
  | "_" => take _ := expect x in ret PatWildcard
  | _ =>
      if String.eqb x "-" ||
        match literal x with
        | Some _ => true
        | _ => false
        end
      then take l := signed_literal in ret (PatLiteral l)
      else take q := qualified in take y := peek in
        if String.eqb y "(" then
          take _ := expect y in take ps := arguments n sub in ret (PatConstr q ps)
        else
          match q with
          | Simple u => ret (PatVar u)
          | _ => fail_at "expected constructor"
          end
  end.

Fixpoint pattern_p n : parser (located pat) :=
  match n with
  | O => fail_at "pattern too deep"
  | S k => fun ts =>
      (take p := position in take a := pat_atom n (pattern_p k) in take x := peek in
       if String.eqb x "as" then take _ := expect x in take y := identifier in
          ret (At p (PatAs (At p a) y)) else ret (At p a)) ts
  end.

Fixpoint many_before {A} n stop (p : parser A) : parser (list A) :=
  match n with
  | O => fail_at "unexpected end of block"
  | S k => fun ts =>
      if String.eqb (node (front ts)) stop then Parsed ([], tl ts)
      else (take a := p in take rest := many_before k stop p in ret (a :: rest)) ts
  end.
(* Consecutive definitions form a single recursive region. *)
Definition join_defs (a b : located stmt) : option (located stmt) :=
  match node a, node b with
  | StmtMutualRegion ds, StmtMutualRegion es =>
      Some (At (pos_of _ a) (StmtMutualRegion (ds ++ es)%list))
  | _, _ => None
  end.

Fixpoint seq_stmt a rest :=
  match rest with
  | [] => a
  | b :: bs =>
      match join_defs a b with
      | Some d => seq_stmt d bs
      | None => At (pos_of _ a) (StmtSeq a (seq_stmt b bs))
      end
  end.

Definition suite n (one : parser (located stmt)) :=
  take _ := suite_start in take s := one in
  take rest := many_before n "<dedent>" one in ret (seq_stmt s rest).

Fixpoint elifs n (body : parser (located stmt)) : parser (list (lexpr * located stmt)) :=
  match n with
  | O => fail_at "invalid elif"
  | S k => fun ts => if String.eqb (node (front ts)) "elif" then
      (take e := expr_p in take s := body in take more := elifs k body in ret ((e, s) :: more)) (tl ts)
      else Parsed ([], ts)
  end.

Fixpoint statement n : parser (located stmt) :=
  match n with
  | O => fail_at "statement too deep"
  | S k => fun ts =>
      let body := suite n (statement k) in
      let p := pos_of _ (front ts) in
      match node (front ts) with
      | "def" =>
          (take f := identifier in take params := type_params n in
          take _ := expect "(" in take args := separated n parameter ")" in
          take _ := expect "->" in take ty := annotation in take s := body in
          ret (At p (StmtMutualRegion [At p (Def f params args ty s)]))) (tl ts)
      | "if" =>
          (take test := expr_p in take yes := body in take bs := elifs n body in take x := peek in
          if String.eqb x "else" then take _ := expect x in take no := body in
           ret (At p (StmtIf test yes bs (Some no)))
          else ret (At p (StmtIf test yes bs None))) (tl ts)
      | "match" =>
          let branch := take _ := expect "case" in take a := tuple_or (pattern_p n) ":" PatTuple in
                      take b := body in ret (a, b) in
          (take e := expr_p in take _ := suite_start in take first := branch in
          take rest := many_before n "<dedent>" branch in
          ret (At p (StmtMatch e (first :: rest)))) (tl ts)
      | _ => (take s := simple_statement in take _ := line_end in ret (At p s)) ts
      end
  end.

Definition dataclass_p n : parser top_stmt :=
  take p := position in take _ := expect "@" in take _ := expect "dataclass" in
  take _ := line_end in take _ := expect "class" in take x := identifier in
  take params := type_params n in take y := peek in
  take base := (if String.eqb y "(" then
    take _ := expect "(" in take t := annotation in take _ := expect ")" in
    match t with
    | TyExprName q ts => ret (Some (q, ts))
    | _ => fail_at "invalid base"
    end
    else ret None) in take _ := suite_start in
  take a := peek in
  take fs := (if String.eqb a "pass" then
    take _ := expect "pass" in take _ := line_end in take _ := expect "<dedent>" in ret []
    else many_before n "<dedent>" (take f := parameter in take _ := line_end in ret f)) in
  ret (TypeDefs [At p (Dataclass x params base fs)]).

Definition top_p n : parser top_stmt :=
  take x := peek in if String.eqb x "@" then dataclass_p n
  else if String.eqb x "type" then
    take p := position in take _ := expect x in take y := identifier in
    take params := type_params n in take _ := expect "=" in take t := annotation in
    take _ := line_end in ret (TypeDefs [At p (TypeStmt y params t)])
  else take s := statement n in ret (Stmt s).

Fixpoint imports_p n : parser (list (located import)) :=
  match n with
  | O => fail_at "too many imports"
  | S k => fun ts =>
      let p := pos_of _ (front ts) in
      match node (front ts) with
      | "from" => (take x := qualified in take _ := expect "import" in
           take ys := separated n identifier "<nl>" in take more := imports_p k in
           ret (At p (FromImport x ys) :: more)) (tl ts)
      | "import" => (take x := qualified in take _ := line_end in take more := imports_p k in
           ret (At p (ImportModule x) :: more)) (tl ts)
      | _ => Parsed ([], ts)
      end
  end.

Fixpoint top_sequence a rest :=
  match rest with
  | [] => a
  | b :: bs =>
      match a, b with
      | Stmt x, Stmt y =>
          match join_defs x y with
          | Some d => top_sequence (Stmt d) bs
          | None => TopSeq a (top_sequence b bs)
          end
      | _, _ => TopSeq a (top_sequence b bs)
      end
  end.

Definition parse_source (s : string) : parsed module_body :=
  let? ts := tokenize s in
  let n := S (List.length ts) in
  let? imports := imports_p n ts in
  let? body := many_before n "<eof>" (top_p n) (snd imports) in
  let top :=
    match fst body with
    | [] => Stmt (here StmtPass)
    | h :: rest => top_sequence h rest
    end in
  Parsed (ModuleBody (fst imports) top).
