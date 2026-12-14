open Printf
open Errors
open Types
open Terms
open Exprs
open Compiler_common
open Pretty
open Stdint

let lower_to_terms (p : sourcespan program) : sourcespan tprogram =
  let rec lower_expr (e : 'a expr) : 'a term =
    match e with
    | EId (name, tag) ->
      begin match name with
      | "i8" -> TmPrimTy (Int I8, tag)
      | "i16" -> TmPrimTy (Int I16, tag)
      | "i32" -> TmPrimTy (Int I32, tag)
      | "i64" -> TmPrimTy (Int I64, tag)
      | "u8" -> TmPrimTy (UInt U8, tag)
      | "u16" -> TmPrimTy (UInt U16, tag)
      | "u32" -> TmPrimTy (UInt U32, tag)
      | "u64" -> TmPrimTy (UInt U64, tag)
      | "bool" -> TmPrimTy (Bool, tag)
      | "char" -> TmPrimTy (Bool, tag)
      | "Region" -> TmPrimTy (Region, tag)
      | "unit" -> TmPrimTy (Unit, tag)
      | _ -> TmVar (name, tag)
      end
    | ELiteral (lit, tag) -> TmLiteral (lit, tag)
    | EPrim1 (op, body, tag) -> TmPrim1 (op, lower_expr body, tag)
    | EPrim2 (op, lhs, rhs, tag) -> TmPrim2 (op, lower_expr lhs, lower_expr rhs, tag)
    | EIf (cond, thn, els, tag) -> TmIf (lower_expr cond, lower_expr thn, lower_expr els, tag)
    | ELet (bindings, body, tag) ->
      begin match bindings with
      | (bind, bind_value, tag) :: rest ->
        begin match bind with
        | BName (name, typ, tag) ->
            let tname, ttyp = (name, Option.map lower_expr typ) in
            TmLet (tname, ttyp, lower_expr bind_value, lower_expr (ELet (rest, body, tag)), tag)
        | BBlank tag -> lower_expr (ESeq (bind_value, ELet (rest, body, tag), tag))
        end
      | [] -> lower_expr body
      end
    | ESeq (t1, t2, tag) -> TmSeq (lower_expr t1, lower_expr t2, tag)
    | EApp (closure, args, tag) ->
        let rec curry_app closure args =
          match args with
          | [last] -> TmApp (closure, lower_expr last, End, tag)
          | first :: rest -> curry_app (TmApp (closure, lower_expr first, Continue, tag)) rest
          | [] -> TmApp (closure, TmLiteral (LitUnit, tag), End, tag)
        in
        curry_app (lower_expr closure) args
    | _ -> ice "Unsupported expr"
  in
  let lower_dfun (d : 'a decl) : string * 'a term =
    match d with
    | DFun fun_sig ->
      begin match fun_sig.fbody with
      | Some body ->
          let lam =
            List.fold_right
              (fun fparam acc ->
                match fparam with
                | FPName (name, typ, piinfo, tag) ->
                    TmLambda
                      ( name,
                        lower_expr typ,
                        acc,
                        { bi_call_type= fun_sig.fcall_type;
                          bi_piinfo= piinfo;
                          bi_app_boundary= Continue },
                        tag ) )
              fun_sig.fparams (lower_expr body)
          in
          (fun_sig.fname, lam)
      | None -> failwith "extern not supported yet"
      end
    | _ -> ice "given non dfun"
  in
  TProgram []
;;
