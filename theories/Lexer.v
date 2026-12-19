From Stdlib Require Import Ascii.
From parseque Require Sized Success Category Induction Combinators NEList.
From PurePy Require Export Syntax.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Inductive parsed (A : Type) :=
  | Parsed (a : A)
  | ParseError (where_ : pos) (message : string).

Arguments Parsed {A} _.
Arguments ParseError {A} _ _.

Definition proceed {A B} (r : parsed A) (f : A -> parsed B) :=
  match r with
  | Parsed a => f a
  | ParseError p msg => ParseError p msg
  end.

Notation "'let?' x ':=' r 'in' f" := (proceed r (fun x => f))
  (at level 200, x name, r at level 100, f at level 200).

Definition token := located string.

Definition digit c := (48 <=? nat_of_ascii c) && (nat_of_ascii c <=? 57).

Definition letter c :=
  let k := nat_of_ascii c in
  (65 <=? k) && (k <=? 90) || (97 <=? k) && (k <=? 122) || (k =? 95) || (128 <=? k).

Definition begins (p : ascii -> bool) s :=
  match s with
  | EmptyString => false
  | String c _ => p c
  end.

Definition member_string s := existsb (String.eqb s).

Module Scan.
Import Sized Success Category Induction Combinators NEList.

Definition chars := SizedList ascii.
Definition scanner A := Parser chars ascii option A.

Definition satisfy {n} (p : ascii -> bool) : scanner ascii n :=
  guard p anyTok.

Definition one {n} (c : ascii) : scanner ascii n := satisfy (Ascii.eqb c).

Definition run {n} (p : ascii -> bool) : scanner string n :=
  Combinators.map (fun xs => string_of_list_ascii (toList xs)) (nelist (satisfy p)).

Definition optional_text (s : option string) :=
  match s with Some text => text | None => "" end.

Definition fraction {n} : scanner string n :=
  (fun ds => "." ++ optional_text ds) <$> randm (one "."%char) (run digit).

Definition exponent {n} : scanner (option ascii * option string) n :=
  let marker := satisfy (fun c => Ascii.eqb c "e"%char || Ascii.eqb c "E"%char) in
  let sign := satisfy (fun c => Ascii.eqb c "+"%char || Ascii.eqb c "-"%char) in
  andm (randm marker sign) (run digit).

Definition number {n} p : scanner (parsed string) n :=
  let build := fun parts =>
    let '(whole, frac) := fst parts in
    let base := whole ++ optional_text frac in
    match snd parts with
    | None => Parsed base
    | Some (_, None) => ParseError p "missing exponent"
    | Some (sign, Some ds) =>
        Parsed (base ++ "e" ++ match sign with None => ds | Some c => String c ds end)
    end in
  build <$> andm (andm (run digit) fraction) exponent.

Definition quoted {n} p c : scanner (parsed string) n :=
  let body := run (fun x => negb (Ascii.eqb c x || (nat_of_ascii x =? 92))) in
  let finish := fun parts =>
    match snd parts with
    | None => ParseError p "unterminated string"
    | Some x =>
        if Ascii.eqb c x then Parsed (String c (optional_text (fst parts) ++ String c ""))
        else ParseError p "unsupported string escape"
    end in
  finish <$> andm (randm (one c) body) anyTok.

Definition punctuation {n} : scanner string n :=
  let pair := fun xy => String (fst xy) (String (snd xy) "") in
  guard (fun s => member_string s ["->"; "**"; "//"; "=="; "!="; "<="; ">="])
    (pair <$> Combinators.and anyTok anyTok) <|>
  ((fun c => String c "") <$> anyOf (list_ascii_of_string "+-*/%=()[]{}:,<>.@|")).

(* Dispatch on the first byte so committed errors (e.g. 1e+) cannot
   backtrack to shorter lexemes. Spaces advance the column only. *)
Definition lexeme {n} p c : scanner (parsed string) n :=
  if letter c then (@Parsed string) <$> run (fun x => letter x || digit x)
  else if digit c then number p
  else if (nat_of_ascii c =? 34) || (nat_of_ascii c =? 39) then quoted p c
  else if Ascii.eqb c " "%char then (@Parsed string) <$> run (Ascii.eqb c)
  else (@Parsed string) <$> punctuation.

Definition lex_line line (row : list ascii) : parsed (list token) :=
  Induction.Fix (fun n => nat -> chars n -> parsed (list token))
    (fun n rec col input =>
       match Sized.value _ _ input with
       | [] => Parsed []
       | c :: _ =>
           if Ascii.eqb c "#"%char then Parsed [] else
           let p := (line, col) in
           match runParser (lexeme p c) (Nat.le_refl n) input with
           | None => ParseError p "unsupported character"
           | Some hit =>
               let? text := Success.value hit in
               let? rest := call rec (small hit) (col + length text) (leftovers hit) in
               if Ascii.eqb c " "%char then Parsed rest else Parsed (At p text :: rest)
           end
       end) (List.length row) 0 (mkSizedList row).

(* Terminate the final physical line explicitly, including the empty line
   after a trailing newline. Strip CR only at the end of a row. *)
Definition physical_line {n} : scanner (list ascii) n :=
  let lf := ascii_of_nat 10 in
  let body := nelist (satisfy (fun c => negb (Ascii.eqb c lf))) in
  let strip := fun row =>
    match row with
    | None => []
    | Some xs =>
        let cs := toList xs in
        if Ascii.eqb (last cs lf) (ascii_of_nat 13) then removelast cs else cs
    end in
  strip <$> lmand body (one lf).

Definition rows s :=
  let input := (list_ascii_of_string s ++ [ascii_of_nat 10])%list in
  match runParser (nelist physical_line) (Nat.le_refl _) (mkSizedList input) with
  | Some hit =>
      match size hit with
      | 0 => Parsed (toList (Success.value hit))
      | _ => ParseError (1, 0) "invalid line"
      end
  | None => ParseError (1, 0) "invalid line"
  end.

End Scan.

Definition span (p : ascii -> bool) (s : string) : string * string :=
  let input := Sized.mkSizedList (list_ascii_of_string s) in
  match Combinators.runParser (Scan.run p) (Nat.le_refl _) input with
  | None => ("", s)
  | Some hit => (Success.value hit, string_of_list_ascii (Sized.value _ _ (Success.leftovers hit)))
  end.

(* Nonempty lines change indentation. Dedents must land on a previous
   indentation level, even when a block closes several scopes at once. *)
Fixpoint indentation p (col : nat) stack : parsed (list token * list nat) :=
  match stack with
  | [] => ParseError p "inconsistent indentation"
  | top :: rest =>
      if col =? top then Parsed ([], stack)
      else if top <? col then ParseError p "inconsistent indentation"
      else let? r := indentation p col rest in Parsed (At p "<dedent>" :: fst r, snd r)
  end.

Fixpoint lex_lines line stack rows : parsed (list token) :=
  match rows with
  | [] =>
      let? last := indentation (line, 0) 0 stack in
      Parsed (fst last ++ [At (line, 0) "<eof>"])%list
  | row :: rest =>
      let? tokens := Scan.lex_line line row in
      let? change :=
        match tokens with
        | [] => Parsed ([], stack)
        | At p _ :: _ =>
            if hd 0 stack <? snd p then Parsed ([At p "<indent>"], snd p :: stack)
            else indentation p (snd p) stack
        end in
      let? more := lex_lines (S line) (snd change) rest in
      match tokens with
      | [] => Parsed more
      | _ => Parsed (fst change ++ tokens ++ At (line, List.length row) "<nl>" :: more)%list
      end
  end.

Definition tokenize s := let? rows := Scan.rows s in lex_lines 1 [0] rows.
