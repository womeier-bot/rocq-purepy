From PurePy Require Import Importer Correctness.
Local Open Scope string_scope.
Local Open Scope nat_scope.

From PurePyTests Extra Dependency "even.py" as even_file.
ReadFileString even_file As even_source.

Example insufficient_fuel : run_source 100 even_source [] = Parsed None.
Proof.
  vm_compute. reflexivity.
Qed.

Example recursion_completes :
  run_source 2000 even_source [] = Parsed (Some ([vbool true], Aborts (SystemExit 0))).
Proof.
  vm_compute. reflexivity.
Qed.

Example malformed_source :
  match parse_source "print(2 + )" with
  | ParseError (1, 10) _ => True
  | _ => False
  end.
Proof.
  vm_compute. exact I.
Qed.

Example comment_and_layout :
  let crlf := String (Ascii.ascii_of_nat 13) (String (Ascii.ascii_of_nat 10) "") in
  tokenize ("  x" ++ crlf ++ "# ignored" ++ crlf ++ "y") =
    Parsed [At (1, 2) "<indent>"; At (1, 2) "x"; At (1, 3) "<nl>";
            At (3, 0) "<dedent>"; At (3, 0) "y"; At (3, 1) "<nl>"; At (4, 0) "<eof>"].
Proof.
  vm_compute. reflexivity.
Qed.

Example invalid_exponent :
  tokenize "x = 1E+" = ParseError (1, 4) "missing exponent".
Proof.
  vm_compute. reflexivity.
Qed.

Example unterminated_string :
  tokenize "print('abc)" = ParseError (1, 6) "unterminated string".
Proof.
  vm_compute. reflexivity.
Qed.
