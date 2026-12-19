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
