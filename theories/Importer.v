From ReadFile Require Export ReadFile.
From PurePy Require Export Parser Programs.
From Stdlib Require Import Ascii.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* ReadFileString computes a primitive byte string. Only the file read
   crosses the plugin boundary; parsing and execution are Gallina functions. *)
Definition contents (s : PrimString.string) : String.string :=
  string_of_list_ascii
    (map (fun i => ascii_of_nat (Z.to_nat (Uint63.to_Z
      (PrimString.get s (Uint63.of_Z (Z.of_nat i))))))
      (seq 0 (Z.to_nat (Uint63.to_Z (PrimString.length s))))).

Definition import_module s := parse_source (contents s).

Fixpoint import_modules (files : list (name * PrimString.string)) : parsed program :=
  match files with
  | [] => Parsed []
  | (q, s) :: rest =>
      let? m := import_module s in
      let? ms := import_modules rest in Parsed ((q, m) :: ms)
  end.

Definition import_program s := import_modules [(Simple "__main__", s)].

Definition run_source fuel s argv :=
  let? p := import_program s in Parsed (run_program fuel p argv).
