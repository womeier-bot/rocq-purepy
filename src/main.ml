module Integer = Z
open Interpreter

let fail code msg = prerr_endline msg; exit code
let usage = "Usage: rocq-purepy [--fuel N] FILE.py [ARG ...]"

let read path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let quote s =
  let buf = Buffer.create 16 in
  Buffer.add_char buf '\'';
  String.iter (function
    | ('\'' | '\\') as c -> Buffer.add_char buf '\\'; Buffer.add_char buf c
    | '\n' -> Buffer.add_string buf "\\n"
    | '\t' -> Buffer.add_string buf "\\t"
    | '\r' -> Buffer.add_string buf "\\r"
    | c -> Buffer.add_char buf c) s;
  Buffer.add_char buf '\'';
  Buffer.contents buf

(* OCaml's string_of_float truncates to 12 significant digits. Find the
   shortest decimal precision that round-trips, then use Python's cutoffs. *)
let float_repr f =
  if not (Float.is_finite f) then
    (if Float.is_nan f then "nan" else if f < 0. then "-inf" else "inf")
  else
    let rec shortest places =
      let s = Printf.sprintf "%.*e" places f in
      if places < 16 && float_of_string s <> f then shortest (places + 1)
      else
        let e = String.index s 'e' + 1 in
        let exponent = int_of_string (String.sub s e (String.length s - e)) in
        if exponent < -4 || exponent >= 16 then s
        else Printf.sprintf "%.*f" (max 1 (places - exponent)) f
    in
    shortest 0

let rec repr = function
  | VLit (LitInt z) -> Integer.to_string z
  | VLit (LitString s) -> quote s
  | VLit (LitFloat f) -> float_repr (Float64.to_float f)
  | VLit (LitBool b) -> if b then "True" else "False"
  | VLit LitNone -> "None"
  | VList vs -> "[" ^ String.concat ", " (List.map repr vs) ^ "]"
  | VTuple vs ->
      "(" ^ String.concat ", " (List.map repr vs) ^
      (match vs with [_] -> ",)" | _ -> ")")
  | VDict kvs ->
      let entry (k, v) = quote k ^ ": " ^ repr v in
      "{" ^ String.concat ", " (List.map entry kvs) ^ "}"
  | VObject (c, kvs) ->
      let field (k, v) = k ^ "=" ^ repr v in
      let cls = List.hd (List.rev (String.split_on_char '.' c.class_name)) in
      cls ^ "(" ^ String.concat ", " (List.map field kvs) ^ ")"
  | _ -> fail 4 "unsupported output value"

let finish = function
  | Aborts (SystemExit z) -> exit (Integer.to_int (Integer.extract z 0 8))
  | Aborts (Undef | Excluded) -> fail 4 "undefined behavior"
  | Aborts exn ->
      fail 1 (match exn with
        | AssertionError None -> "AssertionError"
        | AssertionError (Some msg) -> "AssertionError: " ^ msg
        | TypeError -> "TypeError"
        | NameError -> "NameError"
        | IndexError -> "IndexError"
        | AttributeError -> "AttributeError"
        | KeyError -> "KeyError"
        | ValueError -> "ValueError"
        | OverflowError -> "OverflowError"
        | ZeroDivisionError -> "ZeroDivisionError"
        | SystemExit _ | Undef | Excluded -> assert false)
  | Stuck | Val _ -> fail 6 "interpreter stuck"

let run fuel file args =
  match parse_source (read file) with
  | ParseError ((line, col), msg) ->
      fail 2 (Printf.sprintf "%s:%d:%d: %s" file line col msg)
  | Parsed body ->
      match run_program fuel [Simple "__main__", body] (file :: args) with
      | None -> fail 7 "out of fuel"
      | Some (output, status) ->
          List.iter (function
            | VLit (LitString s) -> print_endline s
            | v -> print_endline (repr v)) output;
          finish status

let () =
  try
    match List.tl (Array.to_list Sys.argv) with
    | ["--help"] | ["-h"] -> print_endline usage
    | "--fuel" :: n :: file :: args ->
        (match int_of_string_opt n with
         | Some fuel when fuel >= 0 -> run fuel file args
         | _ -> fail 2 usage)
    | file :: args when not (String.starts_with ~prefix:"-" file) -> run 5000 file args
    | _ -> fail 2 usage
  with Sys_error msg -> fail 2 msg
