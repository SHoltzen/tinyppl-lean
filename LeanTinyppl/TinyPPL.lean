import Lean
import Batteries.Data.Rat.Basic
import Std.Data.HashMap
open Std

inductive PureE
| True
| False
| Ident (s : String)
| Ite (g: PureE) (thn: PureE) (els: PureE)
deriving BEq

inductive ProbE
| Flip (p : Rat)
| Bind (s : String) (e1 : ProbE) (e2 : ProbE)
| Pure (e : PureE)
deriving BEq

def Env := HashMap String Bool

def interp_pure (env : Env) (e : PureE) : IO Bool :=
  match e with
  | .True => pure true
  | .False => pure false
  | .Ident s =>
    match HashMap.get? env s with
    | some v => pure v
    | none => throw $ IO.userError s!"unbound identifier"
  | .Ite g thn els => do
    let guard_v ← interp_pure env g;
    if guard_v then (interp_pure env thn) else (interp_pure env els)

notation "〚" e "〛ₚ" rho => interp_pure rho e

def interp_prob (env : Env) (e : ProbE) (v : Bool) : IO Rat :=
  match e with
  | .Flip p => pure $ if v then p else 1 - p
  | .Bind x e1 e2 => do
    let e1t ← interp_prob env e1 true;
    let e2t ← interp_prob (HashMap.insert env x true) e2 v;
    let e2f ← interp_prob (HashMap.insert env x false) e2 v;
    pure $ e1t * e2t + (1-e1t) * e2f
  | .Pure e => do
    let ve ← 〚 e 〛ₚ env;
    pure $ if ve = v then 1 else 0

-- a TinyPPL parser and elaborator
open Lean Elab Meta
declare_syntax_cat tiny_ppl
syntax scientific : tiny_ppl
syntax "flip" tiny_ppl : tiny_ppl
syntax tiny_ppl "←" tiny_ppl ";" tiny_ppl : tiny_ppl
syntax "pure" tiny_ppl : tiny_ppl
syntax ident : tiny_ppl
syntax "(" tiny_ppl ")" : tiny_ppl
syntax "true" : tiny_ppl
syntax "false" : tiny_ppl
syntax "if" tiny_ppl "then" tiny_ppl "else" tiny_ppl : tiny_ppl
syntax "(" tiny_ppl ")" : tiny_ppl

partial def elabTinyPPL : Syntax → MetaM Expr
  | `(tiny_ppl| ( $e:tiny_ppl )) => elabTinyPPL e
  | `(tiny_ppl| true) => mkAppM ``PureE.True  #[]
  | `(tiny_ppl| false) => mkAppM ``PureE.False  #[]
  | `(tiny_ppl| flip $n:scientific) => do
    let (n1, b, n2) := n.getScientific;
    let e1 ← mkAppM ``Rat.ofScientific #[mkNatLit n1, if b then .const ``Bool.true [] else .const ``Bool.false [], mkNatLit n2];
    mkAppM ``ProbE.Flip #[ e1 ]
  | `(tiny_ppl| $id:ident ← $e1:tiny_ppl; $e2:tiny_ppl) => do
    let elab_e1 ← elabTinyPPL e1
    let elab_e2 ← elabTinyPPL e2
    mkAppM ``ProbE.Bind #[mkStrLit id.getId.toString, elab_e1, elab_e2]
  | `(tiny_ppl| pure $e:tiny_ppl) => do
    let elab_e ← elabTinyPPL e
    mkAppM ``ProbE.Pure #[elab_e]
  | `(tiny_ppl| if $g:tiny_ppl then $thn:tiny_ppl else $els:tiny_ppl) =>  do
    let elab_g ← elabTinyPPL g
    let elab_thn ← elabTinyPPL thn
    let elab_els ← elabTinyPPL els
    mkAppM ``PureE.Ite #[elab_g, elab_thn, elab_els]
  | `(tiny_ppl| $id:ident) =>
    mkAppM ``PureE.Ident #[mkStrLit id.getId.toString]
  | _ => throwUnsupportedSyntax

elab "tinyppl" "{" p:tiny_ppl "}" : term => elabTinyPPL p

#eval (interp_prob (HashMap.empty)
  (tinyppl {
    x ← flip 0.5;
    pure (if true then x else false)
  })
  True)
