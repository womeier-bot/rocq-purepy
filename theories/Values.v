From PurePy Require Export Syntax.
From Stdlib Require PArray PrimString.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Open Scope bool_scope.

Inductive prim :=
  | PrimLen
  | PrimRound
  | PrimExit.

Record class_info := ClassInfo {
  class_name : string; parents : list string; field_names : list var
}.

Inductive value :=
  | VLit (l : lit)
  | VList (vs : list value)
  | VTuple (vs : list value)
  | VDict (items : list (string * value))
  | VClass (c : class_info)
  | VObject (c : class_info) (fs : list (var * value))
  | VLamClosure (rho : list (var * value)) (xs : list var) (body : located expr)
  | VDefClosure (rho : list (var * value)) (ds : list (located func)) (d : func)
  | VModule (exports : list (var * value))
  | VArray (data : PArray.array value)
  | VBytes (data : PrimString.string)
  | VRuntime (symbol : string) (arity : nat) (classes : list (var * class_info)) (held : list value)
  | VTypeAlias (q : string)
  | VUnbound
  | VPrim (p : prim)
  | VPredef (x : var).

Definition env := list (var * value).

Definition vint z := VLit (LitInt z).

Definition vstr s := VLit (LitString s).

Definition vbool b := VLit (LitBool b).

Definition vfloat f := VLit (LitFloat f).

Definition none := VLit LitNone.

Inductive termination_kind :=
  | TypeError
  | IndexError
  | KeyError
  | OverflowError
  | ValueError
  | ZeroDivisionError
  | AssertionError (msg : option string)
  | AttributeError
  | NameError
  | SystemExit (code : Z)
  | Undef
  | Excluded.

Inductive result (A : Type) :=
  | Val (a : A)
  | Aborts (k : termination_kind)
  | Stuck.

Arguments Val {A} _.
Arguments Aborts {A} _.
Arguments Stuck {A}.

Definition bind {A B} (r : result A) (f : A -> result B) :=
  match r with
  | Val a => f a
  | Aborts k => Aborts k
  | Stuck => Stuck
  end.

Notation "'let!' x ':=' r 'in' f" := (bind r (fun x => f))
  (at level 200, x name, r at level 100, f at level 200).

Fixpoint lookup {A} (x : string) (m : list (string * A)) :=
  match m with
  | [] => None
  | (y, a) :: rest => if String.eqb x y then Some a else lookup x rest
  end.

Fixpoint put {A} (m : list (string * A)) (kv : string * A) :=
  match m with
  | [] => [kv]
  | h :: t => if String.eqb (fst h) (fst kv) then kv :: t else h :: put t kv
  end.

Definition read_var (rho : env) x :=
  match lookup x rho with
  | Some VUnbound | None => Aborts NameError
  | Some v => Val v
  end.

Definition attribute v x :=
  match v with
  | VObject _ fs | VModule fs =>
      match lookup x fs with
      | Some u => Val u
      | None => Aborts AttributeError
      end
  | _ => Aborts Excluded
  end.

Fixpoint resolve rho q :=
  match q with
  | Simple x => read_var rho x
  | Qualified p x => let! v := resolve rho p in attribute v x
  end.

Definition range_class := ClassInfo "builtins.range" [] ["start"; "stop"].

Definition is_range c := String.eqb (class_name c) "builtins.range".

Definition builtins : env :=
  [("range", VClass range_class); ("len", VPrim PrimLen); ("round", VPrim PrimRound)].

Definition elems v :=
  match v with
  | VList vs | VTuple vs => Some vs
  | VLit (LitString s) => Some (map (fun c => vstr (String c "")) (list_ascii_of_string s))
  | _ => None
  end.

Definition iter v :=
  match v with
  | VDict kvs => Some (map (fun kv => vstr (fst kv)) kvs)
  | VObject c [(_, VLit (LitInt a)); (_, VLit (LitInt b))] =>
      if is_range c then Some (map (fun i => vint (a + Z.of_nat i)) (seq 0 (Z.to_nat (b-a))))
      else None
  | _ => elems v
  end.

Definition getitem v key :=
  match v with
  | VDict kvs =>
      match key with
      | VLit (LitString s) =>
          match lookup s kvs with
          | Some w => Val w
          | None => Aborts KeyError
          end
      | _ => Aborts Excluded
      end
  | VObject c _ => Aborts (if is_range c then Excluded else TypeError)
  | _ =>
      match elems v, key with
      | Some vs, VLit (LitInt i) =>
          let j := if i <? 0 then Z.of_nat (List.length vs) + i else i in
          if j <? 0 then Aborts IndexError else
          match nth_error vs (Z.to_nat j) with
          | None => Aborts IndexError
          | Some w => Val w
          end
      | Some _, VLit (LitBool _) => Aborts Excluded
      | _, _ => Aborts TypeError
      end
  end.

(* Exact dyadics for mixed numeric comparison and round-to-even. *)
Definition dyadic l : option (Z * Z) :=
  match l with
  | LitInt i => Some (i, 0)
  | LitFloat f =>
      match Prim2SF f with
      | S754_zero _ => Some (0, 0)
      | S754_finite s m e => Some (if s then Z.neg m else Z.pos m, e)
      | _ => None
      end
  | _ => None
  end.

Definition as_float l :=
  match l with
  | LitInt i => SF2Prim (binary_normalize 53 1024 i 0 false)
  | LitFloat f => f
  | _ => (0.0)%float
  end.

Definition numeric l :=
  match l with
  | LitInt _ | LitFloat _ => true
  | _ => false
  end.

Definition nan l :=
  match l with
  | LitFloat f => PrimFloat.is_nan f
  | _ => false
  end.

Definition num_compare a b :=
  match dyadic a, dyadic b with
  | Some (i, e), Some (j, d) => Z.compare (Z.shiftl i (e - Z.min e d)) (Z.shiftl j (d - Z.min e d))
  | _, _ =>
      let x := as_float a in let y := as_float b in
      if PrimFloat.ltb x y then Lt else if PrimFloat.ltb y x then Gt else Eq
  end.

Definition round_even i d :=
  let q := i / d in
  match Z.compare (2*(i mod d)) d with
  | Lt => q
  | Eq => if Z.even q then q else q+1
  | Gt => q+1
  end.

Definition primitive p (vs : list value) :=
  match p, vs with
  | PrimLen, [v] =>
      match iter v with
      | Some xs => Val (vint (Z.of_nat (List.length xs)))
      | None => Aborts TypeError
      end
  | PrimRound, [VLit (LitBool _)] => Aborts Excluded
  | PrimRound, [VLit l; VLit d] =>
      match l, d with
      | (LitBool _ | LitInt _ | LitFloat _), (LitInt _ | LitBool _ | LitNone) => Aborts Excluded
      | _, _ => Aborts TypeError
      end
  | PrimRound, [VLit l] =>
      match dyadic l with
      | Some (i, e) => Val (vint (round_even (Z.shiftl i (Z.max 0 e)) (2 ^ Z.max (-e) 0)))
      | None => Aborts (if nan l then ValueError else if numeric l then OverflowError else TypeError)
      end
  | PrimExit, [VLit (LitInt n)] => Aborts (SystemExit n)
  | PrimExit, [] | PrimExit, [_] => Aborts Excluded
  | _, _ => Aborts TypeError
  end.

Definition lit_equal a b :=
  match a, b with
  | LitNone, LitNone => Val true
  | LitString x, LitString y => Val (String.eqb x y)
  | LitBool x, LitBool y => Val (Bool.eqb x y)
  | LitBool _, l | l, LitBool _ => if numeric l then Aborts Undef else Val false
  | _, _ => if numeric a && numeric b then
      if nan a && nan b then Aborts Undef else
      Val (negb (nan a || nan b) &&
        match num_compare a b with
        | Eq => true
        | _ => false
        end)
      else Val false
  end.

Definition callable v :=
  match v with
  | VLamClosure _ _ _ | VDefClosure _ _ _ | VPrim _ | VRuntime _ _ _ _ => true
  | _ => false
  end.

Fixpoint equal (v w : value) {struct v} : result bool :=
  let fix same xs ys :=
    match xs, ys with
    | [], [] => Val true
    | x :: xt, y :: yt => let! b := equal x y in if b then same xt yt else Val false
    | _, _ => Val false
    end in
  let fix same_map xs ys :=
    match xs with
    | [] => Val true
    | (k, x) :: xt =>
        match lookup k ys with
        | None => Val false
        | Some y => let! b := equal x y in if b then same_map xt ys else Val false
        end
    end in
  match v, w with
  | VLit a, VLit b => lit_equal a b
  | VList xs, VList ys | VTuple xs, VTuple ys =>
      if Nat.eqb (List.length xs) (List.length ys) then same xs ys else Val false
  | VDict xs, VDict ys =>
      if Nat.eqb (List.length xs) (List.length ys) then same_map xs ys else Val false
  | VObject c xs, VObject d ys =>
      if String.eqb (class_name c) (class_name d) then
        if is_range c then
          match iter v, iter w with
          | Some [], Some [] => Val true
          | _, _ => same_map xs ys
          end
        else same_map xs ys
      else Val false
  | _, _ => if callable v && callable w then Aborts Undef else Val false
  end.

Fixpoint member v xs :=
  match xs with
  | [] => Val false
  | x :: rest => let! b := equal v x in if b then Val true else member v rest
  end.

Definition contains v w :=
  match w with
  | VList xs | VTuple xs => member v xs
  | VDict xs =>
      match v with
      | VLit (LitString s) => Val (existsb (fun kv => String.eqb s (fst kv)) xs)
      | _ => Aborts Excluded
      end
  | VLit (LitString s) =>
      match v with
      | VLit (LitString t) => Val (
          match index 0 t s with
          | Some _ => true
          | _ => false
          end)
      | _ => Aborts TypeError
      end
  | VObject c _ => Aborts (if is_range c then Excluded else TypeError)
  | _ => Aborts TypeError
  end.

Definition unary op v :=
  match op, v with
  | UOpNot, VLit (LitBool b) => Val (vbool (negb b))
  | UOpPos, VLit l => if numeric l then Val v else Aborts Excluded
  | UOpNeg, VLit (LitInt i) => Val (vint (-i))
  | UOpNeg, VLit (LitFloat f) => Val (vfloat (PrimFloat.opp f))
  | _, _ => Aborts Excluded
  end.

Definition ordered op c :=
  match op, c with
  | BOpLt, Lt | BOpGt, Gt | BOpLeq, Lt | BOpLeq, Eq | BOpGeq, Gt | BOpGeq, Eq => true
  | _, _ => false
  end.

Fixpoint fpow (x : float) (n : positive) :=
  match n with
  | xH => x
  | xO p => let y := fpow x p in PrimFloat.mul y y
  | xI p => let y := fpow x p in PrimFloat.mul x (PrimFloat.mul y y)
  end.

Definition floating op a b :=
  let x := as_float a in let y := as_float b in
  if (
    match a with
    | LitInt _ => PrimFloat.is_infinity x
    | _ => false
    end) ||
     (
       match b with
       | LitInt _ => PrimFloat.is_infinity y
       | _ => false
       end)
  then Aborts OverflowError else
  match op with
  | BOpAdd => Val (vfloat (PrimFloat.add x y))
  | BOpSub => Val (vfloat (PrimFloat.sub x y))
  | BOpMul => Val (vfloat (PrimFloat.mul x y))
  | BOpDiv => if PrimFloat.is_zero y then Aborts ZeroDivisionError else Val (vfloat (PrimFloat.div x y))
  | BOpFloorDiv | BOpMod =>
      if PrimFloat.is_zero y then Aborts ZeroDivisionError else
      match dyadic a, dyadic b with
      | Some (i, e), Some (j, d) =>
          let m := Z.min e d in let u := Z.shiftl i (e-m) in let v := Z.shiftl j (d-m) in
          match op with
          | BOpMod => Val (vfloat (SF2Prim (binary_normalize 53 1024 (u mod v) m (j <? 0))))
          | _ => Val (vfloat (as_float (LitInt (u/v))))
          end
      | Some (i, _), None =>
          if PrimFloat.is_infinity y then
            let opposite := xorb (PrimFloat.ltb x 0.0%float) (PrimFloat.ltb y 0.0%float) in
            match op with
            | BOpMod => Val (vfloat (if i =? 0 then PrimFloat.mul 0.0%float
                (if PrimFloat.ltb y 0.0%float then (-1.0)%float else 1.0%float)
                else if opposite then y else x))
            | _ => Val (vfloat (if negb (i =? 0) && opposite then (-1.0)%float else PrimFloat.div x y))
            end
          else Val (vfloat y)
      | _, _ => Aborts Undef
      end
  | BOpPow =>
      match b with
      | LitInt Z0 => Val (vfloat 1.0%float)
      | LitInt (Z.pos p) =>
          let z := fpow x p in
          if PrimFloat.is_finite x && PrimFloat.is_infinity z then Aborts Undef else Val (vfloat z)
      | LitInt (Z.neg p) => if PrimFloat.is_zero x then Aborts ZeroDivisionError
                            else Val (vfloat (PrimFloat.div 1.0%float (fpow x p)))
      | _ => Aborts Excluded
      end
  | _ => Aborts Excluded
  end.

Definition arithmetic op a b :=
  match a, b with
  | LitInt i, LitInt j =>
      match op with
      | BOpAdd => Val (vint (i+j))
      | BOpSub => Val (vint (i-j))
      | BOpMul => Val (vint (i*j))
      | BOpFloorDiv => if j =? 0 then Aborts ZeroDivisionError else Val (vint (i/j))
      | BOpMod => if j =? 0 then Aborts ZeroDivisionError else Val (vint (i mod j))
      | BOpDiv => if j =? 0 then Aborts ZeroDivisionError else
          let f := ratio_float i j in
          if PrimFloat.is_infinity f then Aborts OverflowError else Val (vfloat f)
      | BOpPow => if j <? 0 then floating op a b else Val (vint (i^j))
      | _ => floating op a b
      end
  | _, _ => if numeric a && numeric b then floating op a b else Aborts Excluded
  end.

Definition binary op v w :=
  match op with
  | BOpEq | BOpNeq | BOpIn | BOpNotIn =>
      let! b :=
        match op with
        | BOpIn | BOpNotIn => contains v w
        | _ =>
            match v, w with
            | VLit a, VLit b => if nan a || nan b then Val false else lit_equal a b
            | _, _ => equal v w
            end
        end in
      Val (vbool (
        match op with
        | BOpNeq | BOpNotIn => negb b
        | _ => b
        end))
  | BOpLt | BOpLeq | BOpGt | BOpGeq =>
      match v, w with
      | VLit (LitString x), VLit (LitString y) => Val (vbool (ordered op (String.compare x y)))
      | VLit a, VLit b => if numeric a && numeric b then
          Val (vbool (negb (nan a || nan b) && ordered op (num_compare a b))) else Aborts Excluded
      | _, _ => Aborts Excluded
      end
  | _ =>
      match op, v, w with
      | BOpAdd, VList xs, VList ys => Val (VList (xs++ys))
      | BOpAdd, VTuple xs, VTuple ys => Val (VTuple (xs++ys))
      | BOpAdd, VLit (LitString x), VLit (LitString y) => Val (vstr (x++y)%string)
      | BOpMul, VList xs, VLit (LitInt i) | BOpMul, VLit (LitInt i), VList xs =>
          Val (VList (List.concat (repeat xs (Z.to_nat i))))
      | BOpMul, VLit (LitString s), VLit (LitInt i) | BOpMul, VLit (LitInt i), VLit (LitString s) =>
          Val (vstr (String.concat "" (repeat s (Z.to_nat i))))
      | _, VLit a, VLit b => arithmetic op a b
      | _, _, _ => Aborts Excluded
      end
  end.
