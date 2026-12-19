From Stdlib Require Import Ascii.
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

Fixpoint span (p : ascii -> bool) (s : string) : string * string :=
  match s with
  | EmptyString => ("", "")
  | String c rest =>
      if p c then let '(a, b) := span p rest in (String c a, b) else ("", s)
  end.

Definition member_string s := existsb (String.eqb s).

Definition number_token p s : parsed (string * string) :=
  let '(whole, rest) := span digit s in
  let '(base, tail) :=
    if prefix "." rest then
      let '(fraction, tail) := span digit (substring 1 (length rest) rest) in
      (whole ++ "." ++ fraction, tail)
    else (whole, rest) in
  if prefix "e" tail || prefix "E" tail then
    let e := substring 1 (length tail) tail in
    let '(sign, more) := if prefix "-" e || prefix "+" e
                        then (substring 0 1 e, substring 1 (length e) e) else ("", e) in
    let '(exponent, leftover) := span digit more in
    if String.eqb exponent "" then ParseError p "missing exponent"
    else Parsed (base ++ "e" ++ sign ++ exponent, leftover)
  else Parsed (base, tail).

Definition lex_one (at_ : pos) (s : string) : parsed (string * string) :=
  match s with
  | EmptyString => ParseError at_ "expected token"
  | String c rest =>
      if letter c then Parsed (span (fun x => letter x || digit x) s)
      else if digit c then number_token at_ s
      else if (nat_of_ascii c =? 34) || (nat_of_ascii c =? 39) then
        let '(body, tail) := span (fun x => negb (Ascii.eqb c x || (nat_of_ascii x =? 92))) rest in
        match tail with
        | String x xs => if Ascii.eqb c x then Parsed (String c (body ++ String c ""), xs)
                         else ParseError at_ "unsupported string escape"
        | _ => ParseError at_ "unterminated string"
        end
      else
        let pair := substring 0 2 s in
        if member_string pair ["->"; "**"; "//"; "=="; "!="; "<="; ">="] then
          Parsed (pair, substring 2 (length rest) s)
        else if existsb (Ascii.eqb c) (list_ascii_of_string "+-*/%=()[]{}:,<>.@|")
             then Parsed (String c "", rest)
             else ParseError at_ "unsupported character"
  end.

Fixpoint lex_line fuel line col s : parsed (list token) :=
  match fuel with
  | O => ParseError (line, col) "invalid token"
  | S n =>
      let '(spaces, input) := span (fun c => nat_of_ascii c =? 32) s in
      let start := col + length spaces in
      if String.eqb input "" || prefix "#" input then Parsed [] else
      let? pair := lex_one (line, start) input in
      let? rest := lex_line n line (start + length (fst pair)) (snd pair) in
      Parsed (At (line, start) (fst pair) :: rest)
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

Fixpoint lex_lines fuel line stack s : parsed (list token) :=
  match fuel with
  | O => ParseError (line, 0) "invalid line"
  | S n =>
      let '(raw, tail) := span (fun c => negb (nat_of_ascii c =? 10)) s in
      let row := if String.eqb (substring (length raw - 1) 1 raw) (String (ascii_of_nat 13) "")
                 then substring 0 (length raw - 1) raw else raw in
      let? tokens := lex_line (S (length row)) line 0 row in
      let? change :=
        match tokens with
        | [] => Parsed ([], stack)
        | At p _ :: _ => if hd 0 stack <? snd p
                       then Parsed ([At p "<indent>"], snd p :: stack)
                       else indentation p (snd p) stack
        end in
      let? more :=
        match tail with
        | EmptyString =>
            let? last := indentation (S line, 0) 0 (snd change) in
            Parsed (fst last ++ [At (S line, 0) "<eof>"])%list
        | String _ rest => lex_lines n (S line) (snd change) rest
        end in
      match tokens with
      | [] => Parsed more
      | _ => Parsed (fst change ++ tokens ++ At (line, length row) "<nl>" :: more)%list
      end
  end.

Definition tokenize s := lex_lines (S (length s)) 1 [0] s.
