(** Rocq extraction primitives. These are only available when explicitly
    linked into an environment. Native integers use canonical uint63 bits. *)
From PurePy Require Export Values.
From Stdlib Require Uint63 Sint63 PrimString PArray.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition encoding := list (var * class_info).

Definition word (i : Uint63.int) := vint (Uint63.to_Z i).

Definition ctor (cs : encoding) x (args : list value) :=
  match lookup x cs with
  | Some c => if Nat.eqb (List.length (field_names c)) (List.length args)
              then Val (VObject c (combine (field_names c) args)) else Stuck
  | None => Stuck
  end.

Definition boolean cs (b : bool) := ctor cs (if b then "true" else "false") [].

Definition word_pair cs (xy : Uint63.int * Uint63.int) :=
  ctor cs "pair" [word (fst xy); word (snd xy)].

Definition word_binary cs symbol x y : result value :=
  match symbol with
  | "i63_add" => Val (word (Uint63.add x y))
  | "i63_sub" => Val (word (Uint63.sub x y))
  | "i63_mul" => Val (word (Uint63.mul x y))
  | "i63_div" => Val (word (Uint63.div x y))
  | "i63_mod" => Val (word (Uint63.mod x y))
  | "i63_land" => Val (word (Uint63.land x y))
  | "i63_lor" => Val (word (Uint63.lor x y))
  | "i63_lxor" => Val (word (Uint63.lxor x y))
  | "i63_lsl" => Val (word (Uint63.lsl x y))
  | "i63_lsr" => Val (word (Uint63.lsr x y))
  | "prim_i63_mulc" => word_pair cs (Uint63.mulc x y)
  | "prim_i63_eqb" => boolean cs (Uint63.eqb x y)
  | "prim_i63_ltb" => boolean cs (Uint63.ltb x y)
  | "prim_i63_leb" => boolean cs (Uint63.leb x y)
  | "prim_i63_ltsb" => boolean cs (Sint63.ltb x y)
  | "prim_i63_lesb" => boolean cs (Sint63.leb x y)
  | "primstring_make" => Val (VBytes (PrimString.make x y))
  | _ => Aborts TypeError
  end.

Definition float_binary cs symbol x y : result value :=
  match symbol with
  | "f64_add" => Val (vfloat (PrimFloat.add x y))
  | "f64_sub" => Val (vfloat (PrimFloat.sub x y))
  | "f64_mul" => Val (vfloat (PrimFloat.mul x y))
  | "f64_div" => Val (vfloat (PrimFloat.div x y))
  | "prim_f64_eqb" => boolean cs (PrimFloat.eqb x y)
  | "prim_f64_ltb" => boolean cs (PrimFloat.ltb x y)
  | "prim_f64_leb" => boolean cs (PrimFloat.leb x y)
  | _ => Aborts TypeError
  end.

Definition runtime_call cs (symbol : string) (vs : list value) : result value :=
  match symbol, vs with
  | "prim_array_make", [_; VLit (LitInt n); d] => Val (VArray (PArray.make (Uint63.of_Z n) d))
  | "prim_array_get", [_; VArray a; VLit (LitInt i)] => Val (PArray.get a (Uint63.of_Z i))
  | "prim_array_set", [_; VArray a; VLit (LitInt i); v] => Val (VArray (PArray.set a (Uint63.of_Z i) v))
  | "prim_array_length", [_; VArray a] => Val (word (PArray.length a))
  | "prim_array_default", [_; VArray a] => Val (PArray.default a)
  | "prim_array_copy", [_; VArray a] => Val (VArray (PArray.copy a))
  | "primstring_length", [VBytes s] => Val (word (PrimString.length s))
  | "primstring_get", [VBytes s; VLit (LitInt i)] => Val (word (PrimString.get s (Uint63.of_Z i)))
  | "primstring_cat", [VBytes s; VBytes t] => Val (VBytes (PrimString.cat s t))
  | "primstring_compare", [VBytes s; VBytes t] =>
      ctor cs (
        match PrimString.compare s t with
        | Eq => "Eq"
        | Lt => "Lt"
        | Gt => "Gt"
        end) []
  | "i63_head0", [VLit (LitInt x)] => Val (word (Uint63.head0 (Uint63.of_Z x)))
  | "prim_i63_diveucl_21", [VLit (LitInt x); VLit (LitInt y); VLit (LitInt z)] =>
      word_pair cs (Uint63.diveucl_21 (Uint63.of_Z x) (Uint63.of_Z y) (Uint63.of_Z z))
  | "prim_f64_of_uint63", [VLit (LitInt x)] => Val (vfloat (PrimFloat.of_uint63 (Uint63.of_Z x)))
  | "prim_f64_ldshiftexp", [VLit (LitFloat x); VLit (LitInt i)] =>
      Val (vfloat (PrimFloat.ldshiftexp x (Uint63.of_Z i)))
  | "prim_f64_frshiftexp", [VLit (LitFloat x)] =>
      let '(m, e) := PrimFloat.frshiftexp x in ctor cs "pair" [vfloat m; word e]
  | "prim_f64_normfr_mantissa", [VLit (LitFloat x)] => Val (word (PrimFloat.normfr_mantissa x))
  | "prim_f64_opp", [VLit (LitFloat x)] => Val (vfloat (PrimFloat.opp x))
  | "f64_abs", [VLit (LitFloat x)] => Val (vfloat (PrimFloat.abs x))
  | "f64_sqrt", [VLit (LitFloat x)] => Val (vfloat (PrimFloat.sqrt x))
  | _, [VLit (LitInt x); VLit (LitInt y)] => word_binary cs symbol (Uint63.of_Z x) (Uint63.of_Z y)
  | _, [VLit (LitFloat x); VLit (LitFloat y)] => float_binary cs symbol x y
  | _, _ => Aborts TypeError
  end.

Definition runtime_apply symbol arity cs held args : result value :=
  let vs := held ++ args in
  match Nat.compare (List.length vs) arity with
  | Lt => Val (VRuntime symbol arity cs vs)
  | Eq => runtime_call cs symbol vs
  | Gt => Aborts TypeError
  end.

Definition runtime_env (cs : encoding) (symbols : list (string * nat)) : env :=
  map (fun '(s, n) => (("rt_" ++ s)%string, VRuntime s n cs [])) symbols.
