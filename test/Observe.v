(* Serialize observable values only; Python handles decimal display of floats. *)
From PurePy Require Export Importer.
From Stdlib Require Import DecimalString Ascii.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition num i := NilZero.string_of_int (Z.to_int i) ++ ";".

Definition text s :=
  String.concat "" (map (fun c => num (Z.of_nat (nat_of_ascii c))) (list_ascii_of_string s)) ++ ".".

Definition floating_text f :=
  match Prim2SF f with
  | S754_zero b => if b then "-" else "+"
  | S754_infinity b => if b then "m" else "p"
  | S754_nan => "n"
  | S754_finite b m e => "f" ++ num (if b then Z.neg m else Z.pos m) ++ num e
  end.

Fixpoint show v : string :=
  match v with
  | VLit (LitInt i) => "i" ++ num i
  | VLit (LitFloat f) => floating_text f
  | VLit (LitBool b) => if b then "T" else "F"
  | VLit LitNone => "N"
  | VLit (LitString s) => "s" ++ text s
  | VList vs => "[" ++ String.concat "" (map show vs) ++ "."
  | VTuple vs => "(" ++ String.concat "" (map show vs) ++ "."
  | VDict kvs => "{" ++ String.concat "" (map (fun kv => text (fst kv) ++ show (snd kv)) kvs) ++ "."
  | VObject c kvs => "o" ++ text (class_name c) ++
      String.concat "" (map (fun kv => text (fst kv) ++ show (snd kv)) kvs) ++ "."
  | _ => "?"
  end.

Definition status k :=
  match k with
  | SystemExit z => "e" ++ num z
  | Excluded | Undef => "e4;"
  | AssertionError (Some s) => "a" ++ text s
  | AssertionError None => "AssertionError"
  | TypeError => "TypeError"
  | NameError => "NameError"
  | KeyError => "KeyError"
  | ValueError => "ValueError"
  | AttributeError => "AttributeError"
  | ZeroDivisionError => "ZeroDivisionError"
  | IndexError => "IndexError"
  | OverflowError => "OverflowError"
  end.

Definition observe (p : parsed program) args :=
  match p with
  | ParseError (l, c) msg => "!" ++ num (Z.of_nat l) ++ num (Z.of_nat c) ++ msg
  | Parsed ms =>
      match run_program 5000 ms args with
      | Some (vs, Aborts k) => String.concat "" (map show vs) ++ ":" ++ status k
      | Some _ => "!stuck"
      | None => "!out of fuel"
      end
  end.
