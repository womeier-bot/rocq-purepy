From Stdlib Require Export List String ZArith Floats.
Export ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** ** Names and source locations *)

Definition var := string.

(** Each located node carries its source line and column. *)
Definition pos := (nat * nat)%type.

Record located (A : Type) := At {
  pos_of : pos;
  node : A
}.

Arguments At {A} _ _.
Arguments node {A} _.

(** Use [here] when constructing examples without source locations. *)
Definition here {A} (a : A) := At (0%nat, 0%nat) a.

(** Calls and constructor patterns both take positional and named arguments. *)
Definition args A := (list A * list (var * A))%type.

(** A qualified name extends its prefix by one component. *)
Inductive name :=
| Simple (x : var)
| Qualified (q : name) (x : var).

Fixpoint dotted q :=
  match q with
  | Simple x => x
  | Qualified p x => (dotted p ++ "." ++ x)%string
  end.

(** ** Literals and patterns *)

Inductive lit :=
| LitInt (i : Z)
| LitFloat (f : PrimFloat.float)
| LitString (s : string)
| LitBool (b : bool)
| LitNone.

(** [PatAs p x] binds the entire matched value to [x] in addition to
    the bindings introduced by [p]. *)
Inductive pat :=
| PatLiteral (l : lit)
| PatVar (x : var)
| PatWildcard
| PatList (ps : list (located pat))
| PatTuple (ps : list (located pat))
| PatConstr (q : name) (ps : args (located pat))
| PatDict (ps : list (string * located pat))
| PatAs (p : located pat) (x : var).

(** ** Operators and expressions *)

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

(** [ExprAnd] and [ExprOr] have separate nodes because they short-circuit.
    [ExprCond yes test no] follows the source order of [yes if test else no]. *)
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

(** Comprehensions process qualifiers from left to right. A generator
    introduces a binding and a guard filters the current bindings. *)
with qualifier :=
| Guard (test : located expr)
| Generator (x : var) (source : located expr).

(** ** Types *)

Inductive prim_ty :=
| Object
| Never
| NoneType
| Bool
| Int
| Float
| Str
| Sized.

(** Source annotations use [TyExprName] for names and their type arguments. *)
Inductive ty_expr :=
| TyExprPrim (p : prim_ty)
| TyExprList (t : ty_expr)
| TyExprTuple (ts : list ty_expr)
| TyExprDict (t : ty_expr)
| TyExprCallable (ts : list ty_expr) (r : ty_expr)
| TyExprLiteral (l : lit)
| TyExprName (q : name) (ts : list ty_expr)
| TyExprUnion (a b : ty_expr).

(** Resolved types distinguish type variables from classes. *)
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

Inductive ty_scheme := TyScheme (xs : list var) (t : ty).

Inductive field_scheme := FieldScheme (xs : list var) (fs : list (var * ty)).

(** ** Imports, statements and functions *)

Inductive import :=
| ImportModule (q : name)
| FromImport (q : name) (xs : list var).

Definition fields := list (var * ty_expr).

(** [StmtSeq] composes two statements. [StmtMutualRegion] groups function
    definitions whose bodies may refer to one another. *)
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
| Def (f : var) (params : list var) (xs : fields)
    (ret : ty_expr) (body : located stmt).

(** ** Module-level declarations and programs *)

Inductive type_def :=
| Dataclass (x : var) (params : list var)
    (base : option (name * list ty_expr)) (fs : fields)
| TypeStmt (x : var) (params : list var) (t : ty_expr).

Inductive top_stmt :=
| Stmt (s : located stmt)
| TopSeq (a b : top_stmt)
| TypeDefs (ds : list (located type_def)).

(** Imports are kept separate so the loader can determine dependencies
    before executing the body. *)
Inductive module_body :=
| ModuleBody (imports : list (located import)) (body : top_stmt).

Definition program := list (name * module_body).
