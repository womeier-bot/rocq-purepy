From Stdlib Require Export List String ZArith Floats.
From Stdlib Require PrimString.
Export ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition var := string.

Definition pos := (nat * nat)%type.

Record located (A : Type) := At { pos_of : pos; node : A }.
Arguments At {A} _ _.
Arguments node {A} _.

Definition here {A} (a : A) := At (0%nat, 0%nat) a.

Definition args A := (list A * list (var * A))%type.

(* A sticky low bit lets binary_normalize round once, even when both
   integers overflow binary64 individually. The denominator is nonzero. *)
Definition ratio_float (a b : Z) :=
  let shift := Z.max 0 (56 + Z.log2 (Z.abs b) - Z.log2 (Z.abs a)) in
  let '(q, r) := Z.div_eucl (Z.shiftl (Z.abs a) shift) (Z.abs b) in
  let m := if Z.eqb r 0 then q else Z.lor q 1 in
  let neg := xorb (Z.ltb a 0) (Z.ltb b 0) in
  SF2Prim (binary_normalize 53 1024 (if neg then Z.opp m else m) (Z.opp shift) neg).

Inductive name :=
  | Simple (x : var)
  | Qualified (q : name) (x : var).

Fixpoint dotted q :=
  match q with
  | Simple x => x
  | Qualified p x => (dotted p ++ "." ++ x)%string
  end.

Inductive lit :=
  | LitInt (i : Z)
  | LitFloat (f : PrimFloat.float)
  | LitString (s : string)
  | LitBool (b : bool)
  | LitNone
  | LitBytes (s : PrimString.string). (* Rocq extraction extension *)

Inductive pat :=
  | PatLiteral (l : lit)
  | PatVar (x : var)
  | PatWildcard
  | PatList (ps : list (located pat))
  | PatTuple (ps : list (located pat))
  | PatConstr (q : name) (ps : args (located pat))
  | PatDict (ps : list (string * located pat))
  | PatAs (p : located pat) (x : var).

Inductive bop :=
  | BOpBitOr
  | BOpEq
  | BOpNeq
  | BOpLt
  | BOpLeq
  | BOpGt
  | BOpGeq
  | BOpAdd
  | BOpSub
  | BOpMul
  | BOpDiv
  | BOpFloorDiv
  | BOpMod
  | BOpPow
  | BOpIn
  | BOpNotIn.

Inductive uop :=
  | UOpNot
  | UOpPos
  | UOpNeg.

Inductive expr :=
  | ExprVar (x : var)
  | ExprLiteral (l : lit)
  | ExprCall (f : located expr) (a : args (located expr))
  | ExprDict (items : list (located expr * located expr))
  | ExprAttribute (e : located expr) (x : var)
  | ExprSubscript (e index : located expr)
  | ExprBinOp (op : bop) (a b : located expr)
  | ExprUnOp (op : uop) (a : located expr)
  | ExprAnd (a b : located expr)
  | ExprOr (a b : located expr)
  | ExprCond (yes test no : located expr)
  | ExprList (es : list (located expr))
  | ExprTuple (es : list (located expr))
  | ExprListComp (body : located expr) (qs : list (located qualifier))
  | ExprDictComp (key body : located expr) (qs : list (located qualifier))
  | ExprLambda (xs : list var) (body : located expr)
with qualifier :=
  | Guard (test : located expr)
  | Generator (x : var) (source : located expr).

Inductive prim_ty :=
  | Object
  | Never
  | NoneType
  | Bool
  | Int
  | Float
  | Str
  | Sized.

Inductive ty_expr :=
  | TyExprPrim (p : prim_ty)
  | TyExprList (t : ty_expr)
  | TyExprTuple (ts : list ty_expr)
  | TyExprDict (t : ty_expr)
  | TyExprCallable (ts : list ty_expr) (r : ty_expr)
  | TyExprLiteral (l : lit)
  | TyExprName (q : name) (ts : list ty_expr)
  | TyExprUnion (a b : ty_expr).

Inductive ty :=
  | TyPrim (p : prim_ty)
  | TyList (t : ty)
  | TyTuple (ts : list ty)
  | TyDict (t : ty)
  | TyCallable (ts : list ty) (r : ty)
  | TyLiteral (l : lit)
  | TyVar (x : var)
  | TyClass (q : name) (ts : list ty)
  | TyUnion (a b : ty).

Inductive sequence_kind :=
  | TupleKind
  | ListKind
  | RangeKind.

Inductive ty_scheme :=
  | TyScheme (xs : list var) (t : ty).

Inductive field_scheme :=
  | FieldScheme (xs : list var) (fs : list (var * ty)).

Inductive import :=
  | ImportModule (q : name)
  | FromImport (q : name) (xs : list var).

Definition fields := list (var * ty_expr).

Inductive stmt :=
  | StmtPass
  | StmtSeq (a b : located stmt)
  | StmtDeclare (x : var) (t : ty_expr)
  | StmtAssign (x : var) (t : option ty_expr) (e : located expr)
  | StmtExpr (e : located expr)
  | StmtPrint (e : located expr)
  | StmtAssert (test : located expr) (message : option (located expr))
  | StmtReturn (e : option (located expr))
  | StmtIf (test : located expr) (yes : located stmt)
      (elifs : list (located expr * located stmt)) (no : option (located stmt))
  | StmtMatch (e : located expr) (cases : list (located pat * located stmt))
  | StmtMutualRegion (ds : list (located func))
with func :=
  | Def (f : var) (params : list var) (xs : fields) (ret : ty_expr) (body : located stmt).

Inductive type_def :=
  | Dataclass (x : var) (params : list var) (base : option (name * list ty_expr)) (fs : fields)
  | TypeStmt (x : var) (params : list var) (t : ty_expr).

Inductive top_stmt :=
  | Stmt (s : located stmt)
  | TopSeq (a b : top_stmt)
  | TypeDefs (ds : list (located type_def)).

Inductive module_body :=
  | ModuleBody (imports : list (located import)) (body : top_stmt).

Definition program := list (name * module_body).
