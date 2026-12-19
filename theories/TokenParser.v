From PurePy Require Export Lexer.
From Stdlib Require Import PeanoNat Bool.
From parseque Require Import Category Sized Success Induction Combinators.

Local Open Scope nat_scope.
Local Open Scope string_scope.

(* Parseque's effect carries the lexer's located diagnostics. *)
#[local] Instance parsed_functor : RawFunctor parsed :=
  MkRawFunctor (fun _ _ f r => let? a := r in Parsed (f a)).

#[local] Instance parsed_applicative : RawApplicative parsed :=
  MkRawApplicative (@Parsed) (fun _ _ f r => let? g := f in fmap g r).

#[local] Instance parsed_monad : RawMonad parsed :=
  {| _bind := @proceed |}.

#[local] Instance parsed_alternative : RawAlternative parsed :=
  MkRawAlternative (fun _ => ParseError (0, 0) "unexpected end of input")
    (fun _ r other =>
       match r with
       | Parsed _ => r
       | ParseError _ _ => other tt
       end).

Definition tokens := SizedList token.
Local Arguments Sized.value {_ _ _} _.
Definition consuming := Parser tokens token parsed.
Definition front := hd (At (0, 0) "<eof>").

(* Lookahead and optional suffixes can succeed without consuming a token.
   In that case the input is unchanged; otherwise Parseque supplies the
   strictly shorter suffix and the proof that it is smaller. *)
Record parser (A : Type) := {
  run_tokens : forall n, tokens n -> parsed (A + Success tokens token A n)
}.
Arguments run_tokens {_} _ {_} _.

Definition ret {A} (a : A) : parser A :=
  {| run_tokens := fun _ _ => Parsed (inl a) |}.

Definition inspect {A} (f : list token -> A) : parser A :=
  {| run_tokens := fun _ ts => Parsed (inl (f (Sized.value ts))) |}.

Definition peek := inspect (fun ts => node (front ts)).
Definition peek_second := inspect (fun ts => node (front (tl ts))).
Definition position := inspect (fun ts => pos_of _ (front ts)).

Definition fail_at {A} msg : parser A :=
  {| run_tokens := fun _ ts => ParseError (pos_of _ (front (Sized.value ts))) msg |}.

Definition next {A B} (p : parser A) (f : A -> parser B) : parser B :=
  {| run_tokens := fun _ ts =>
       let? r := run_tokens p ts in
       match r with
       | inl a => run_tokens (f a) ts
       | inr s =>
           let? t := run_tokens (f (Success.value s)) (leftovers s) in
           Parsed (inr
             (match t with
              | inl b => Success.map (fun _ => b) s
              | inr u => Success.lt_lift (small s) u
              end))
       end |}.

Notation "'take' x ':=' p 'in' f" := (next p (fun x => f))
  (at level 200, x name, p at level 100, f at level 200).

Definition consume {A} (msg : string) (p : forall n, consuming A n) : parser A :=
  {| run_tokens := fun n ts =>
       match runParser (p n) (Nat.le_refl n) ts with
       | Parsed s => Parsed (inr s)
       | ParseError _ _ => ParseError (pos_of _ (front (Sized.value ts))) msg
       end |}.

Definition accept {A} msg (f : string -> option A) : parser A :=
  consume msg (fun _ => optionTok (fun t => f (node t))).

Definition expect s : parser unit :=
  accept ("expected " ++ s) (fun x => if String.eqb x s then Some tt else None).

(* A recursive production may use arbitrary lookahead before it commits.
   Only enter the recursive parser on a shorter suffix. *)
Definition recursive {X A} (body : (X -> parser A) -> X -> parser A) (x : X) : parser A :=
  {| run_tokens := fun n ts =>
       Induction.Fix (fun k => X -> tokens k -> parsed (A + Success tokens token A k))
         (fun k rec arg input =>
            let sub := fun y =>
              {| run_tokens := fun m rest =>
                   match Nat.ltb m k as b return Nat.ltb m k = b -> _ with
                   | true => fun eq => call rec (proj1 (Nat.ltb_lt m k) eq) y rest
                   | false => fun _ => ParseError (pos_of _ (front (Sized.value rest)))
                                         "non-consuming recursion"
                   end eq_refl |} in
            run_tokens (body sub arg) input)
         n x ts |}.

Definition run_parser {A} (p : parser A) ts : parsed A :=
  let? r := run_tokens p (mkSizedList ts) in
  match r with
  | inl a => Parsed a
  | inr s => Parsed (Success.value s)
  end.
