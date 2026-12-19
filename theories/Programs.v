From PurePy Require Export Semantics.
Open Scope string_scope.
Open Scope list_scope.
Open Scope bool_scope.

Definition type_name d :=
  match d with
  | Dataclass x _ _ _ | TypeStmt x _ _ => x
  end.

Fixpoint top_names t :=
  match t with
  | Stmt s => assigns (node s)
  | TopSeq a b => top_names a ++ top_names b
  | TypeDefs ds => map (fun d => type_name (node d)) ds
  end.

Definition type_value q rho d :=
  let id := dotted (Qualified q (type_name d)) in
  match d with
  | TypeStmt _ _ _ => Val (VTypeAlias id)
  | Dataclass _ _ base fs =>
      let names := map fst fs in
      match base with
      | None => Val (VClass (ClassInfo id [] names))
      | Some (p, _) =>
          let! c := resolve rho p in
            match c with
            | VClass info => Val (VClass (ClassInfo id (class_name info :: parents info)
                                                  (field_names info ++ names)))
            | _ => Aborts TypeError
            end
      end
  end.

Fixpoint define_types q rho (ds : list (located type_def)) : result env :=
  match ds with
  | [] => Val []
  | d :: rest =>
      let! v := type_value q rho (node d) in
      let entry := (type_name (node d), v) in
      let! more := define_types q (entry :: rho) rest in Val (more ++ [entry])
  end.

Fixpoint top_rule q rho t : rule outcome :=
  match t with
  | Stmt s => execute rho s
  | TopSeq a b => sequence (top_rule q rho a) (fun delta => top_rule q (delta ++ rho) b)
  | TypeDefs ds => with_result (Finish (define_types q rho ds)) (fun delta => Finish (normal delta))
  end.

(* Depth-first loading: imports precede their importer, with a single
   execution for each module even in a diamond dependency graph. *)
Definition source_table (p : program) := map (fun kv => (dotted (fst kv), snd kv)) p.

Fixpoint prefixes q :=
  match q with
  | Simple _ => [q]
  | Qualified p _ => prefixes p ++ [q]
  end.

Definition dependencies p importer i :=
  match i with
  | ImportModule q => prefixes q
  | FromImport q xs =>
      let declared :=
        match lookup (dotted q) (source_table p) with
        | Some (ModuleBody _ t) => top_names t
        | None => []
        end in
      (* A from-import need not initialize packages already containing the importer. *)
      filter (fun a => String.eqb (dotted a) (dotted q) ||
        negb (existsb (fun b => String.eqb (dotted a) (dotted b)) (prefixes importer)))
        (prefixes q) ++ flat_map (fun x =>
        if existsb (String.eqb x) declared then [] else
        match lookup (dotted (Qualified q x)) (source_table p) with
        | None => []
        | Some _ => [Qualified q x]
        end) xs
  end.

Fixpoint load_order (depth : nat) p (done : list name) q : result (list name) :=
  if existsb (fun x => String.eqb (dotted q) (dotted x)) done then Val done else
  match depth with
  | O => Stuck
  | S n =>
      match lookup (dotted q) (source_table p) with
      | None => Stuck
      | Some (ModuleBody imports _) =>
          let! prev := fold_left (fun acc dep =>
            let! seen := acc in load_order n p seen dep)
            (flat_map (fun i => dependencies p q (node i)) imports) (Val done) in
          Val (prev ++ [q])
      end
  end.

Fixpoint root q :=
  match q with
  | Simple x => x
  | Qualified p _ => root p
  end.
(* Install a module under its full path, also exposing it on its parent. *)
Fixpoint install (cache : env) q exports : env :=
  let updated := (dotted q, VModule exports) :: cache in
  match q with
  | Simple _ => updated
  | Qualified parent x =>
      match lookup (dotted parent) cache with
      | Some (VModule fs) => install updated parent ((x, VModule exports) :: fs)
      | _ => updated
      end
  end.

Definition import_env cache i : result env :=
  match i with
  | ImportModule q => let! v := read_var cache (root q) in Val [(root q, v)]
  | FromImport q xs =>
      let! v := read_var cache (dotted q) in
      match v with
      | VModule fs => fill_keys xs fs
      | _ => Stuck
      end
  end.

Fixpoint imports_env cache (is_ : list (located import)) : result env :=
  match is_ with
  | [] => Val []
  | i :: rest => let! xs := import_env cache (node i) in
      let! ys := imports_env cache rest in Val (ys ++ xs)
  end.

Definition module_rule cache q m :=
  let '(ModuleBody is_ t) := m in
  with_result (Finish (imports_env cache is_)) (fun imported =>
    sequence (Finish (normal (("__name__", vstr (dotted q)) :: imported))) (fun delta =>
      top_rule q (unbound (top_names t) ++ delta ++ builtins) t)).

Fixpoint modules_rule p cache qs : rule outcome :=
  match qs with
  | [] => Finish (normal [])
  | q :: rest =>
      match lookup (dotted q) (source_table p) with
      | None => Finish ([], Stuck)
      | Some m =>
          then_rule (module_rule cache q m) (fun o =>
            match o with
            | (us, Val (Assigns delta)) =>
                then_rule (modules_rule p (install cache q delta) rest)
                  (fun o' => Finish (us ++ fst o', snd o'))
            | (us, Val (Returns _)) => Finish (us, Stuck)
            | _ => Finish o
            end)
      end
  end.

Definition initial_modules (argv : list string) : env :=
  [("builtins", VModule builtins);
   ("sys", VModule [("__name__", vstr "sys"); ("exit", VPrim PrimExit); ("argv", VList (map vstr argv))]);
   ("dataclasses", VModule [("dataclass", VPredef "dataclass")]);
   ("typing", VModule (map (fun x => (x, VPredef x)) ["Callable"; "Literal"; "Never"; "Sized"]))].

Definition program_rule (p : program) argv : rule outcome :=
  let cache := initial_modules argv in
  let seen := map (fun kv => Simple (fst kv)) cache in
  with_result (Finish (load_order (List.length p) p seen (Simple "__main__")))
    (fun qs => then_rule (modules_rule p cache (skipn (List.length seen) qs))
      (fun o =>
        match o with
        | (us, Val (Assigns _)) => Finish (us, Aborts (SystemExit 0))
        | _ => Finish o
        end)).

Definition eval_program p argv := derives (program_rule p argv).

Definition run_program fuel p argv := run fuel (program_rule p argv).
