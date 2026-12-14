From PurePy Require Export Values.
Open Scope bool_scope.
Open Scope list_scope.

Definition matching := result (option env).
Definition matched (rho : env) : matching := Val (Some rho).

Definition merge_match (a b : matching) : matching :=
  let! x := a in
  match x with
  | None => Val None
  | Some xs => let! y := b in Val (option_map (fun ys => ys ++ xs) y)
  end.

Fixpoint distinct (xs : list var) :=
  match xs with
  | [] => true
  | x :: rest => negb (existsb (String.eqb x) rest) && distinct rest
  end.

Fixpoint matches (rho : env) (p : pat) (v : value) {struct p} : matching :=
  let fix positional ps vs :=
    match ps, vs with
    | [], _ => matched []
    | _, [] => Val None
    | h :: t, u :: us => merge_match (matches rho (node h) u) (positional t us)
    end in
  let fix keyed ps fs :=
    match ps with
    | [] => matched []
    | (k, h) :: t =>
        match lookup k fs with
        | None => Val None
        | Some u => merge_match (matches rho (node h) u) (keyed t fs)
        end
    end in
  match p with
  | PatVar x => matched [(x, v)]
  | PatWildcard => matched []
  | PatAs h x => merge_match (matches rho (node h) v) (matched [(x, v)])
  | PatLiteral l =>
      match l, v with
      | LitInt _, VLit (LitFloat _) => Aborts Excluded
      | LitBool _, VLit (LitInt _) | LitBool _, VLit (LitFloat _) => Val None
      | _, _ => let! b := equal (VLit l) v in if b then matched [] else Val None
      end
  | PatList ps | PatTuple ps =>
      match p, v with
      | PatList _, VList vs | PatTuple _, VTuple vs =>
          if Nat.eqb (List.length ps) (List.length vs) then positional ps vs else Val None
      | _, VList _ | _, VTuple _ => Aborts Excluded
      | _, VObject c _ => if is_range c then Aborts Excluded else Val None
      | _, _ => Val None
      end
  | PatDict ps =>
      match v with
      | VDict fs =>
          if forallb (fun kv => existsb (String.eqb (fst kv)) (map fst fs)) ps
                    then keyed ps fs else Val None
      | _ => Val None
      end
  | PatConstr q (ps, ks) =>
      let! u := resolve rho q in
      match u, v with
      | VClass c, VObject d fs =>
          if existsb (String.eqb (class_name c)) (class_name d :: parents d) then
            let n := List.length ps in
            if is_range c then Aborts (if Nat.eqb n 0 then Excluded else TypeError)
            else if Nat.leb n (List.length (field_names c)) &&
                    distinct (firstn n (field_names c) ++ map fst ks)
                 then merge_match (positional ps (map snd fs)) (keyed ks fs)
                 else Aborts TypeError
          else Val None
      | VClass _, _ => Val None
      | VPredef _, _ => Aborts Excluded
      | _, _ => Aborts TypeError
      end
  end.

Fixpoint dispatch rho v (cases : list (located pat * located stmt)) :=
  match cases with
  | [] => Val ([], here StmtPass)
  | (p, s) :: rest => let! r := matches rho (node p) v in
      match r with
      | Some delta => Val (delta, s)
      | None => dispatch rho v rest
      end
  end.

(* Python determines local names for the entire body before entering it. *)
Fixpoint binds (p : pat) : list var :=
  match p with
  | PatVar x => [x]
  | PatAs h x => x :: binds (node h)
  | PatList ps
  | PatTuple ps => flat_map (fun h => binds (node h)) ps
  | PatDict ks => flat_map (fun kv => binds (node (snd kv))) ks
  | PatConstr _ (ps, ks) => flat_map (fun h => binds (node h)) ps ++
                            flat_map (fun kv => binds (node (snd kv))) ks
  | _ => []
  end.

Definition def_name d :=
  match d with
  | Def f _ _ _ _ => f
  end.

Fixpoint assigns (s : stmt) : list var :=
  match s with
  | StmtDeclare x _ | StmtAssign x _ _ => [x]
  | StmtSeq a b => assigns (node a) ++ assigns (node b)
  | StmtIf _ a branches b =>
      assigns (node a) ++ flat_map (fun kv => assigns (node (snd kv))) branches ++
      match b with
      | None => []
      | Some t => assigns (node t)
      end
  | StmtMatch _ cs =>
      flat_map (fun kv => binds (node (fst kv)) ++ assigns (node (snd kv))) cs
  | StmtMutualRegion ds => map (fun d => def_name (node d)) ds
  | _ => []
  end.

Definition unbound xs : env := map (fun x => (x, VUnbound)) xs.

Definition closures rho ds : env :=
  map (fun d => (def_name (node d), VDefClosure rho ds (node d))) ds.
