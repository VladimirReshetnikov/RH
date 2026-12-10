import ConciseIPRA.Deduction
import Lean.Elab.Tactic

/-!
# Named specialization for object-language derivations

A sibling to the goal-closing `ipra_elim`: `ipra_specialize h at t as name [with [...]] [using [...]]`
instantiates a universally quantified derivation `h` at `t`, simplifies the substituted formula with
`Syn.inst_zero`, `Syn.subst_inst_shift`, and any supplied lemmas, discharges explicitly supplied
object-language premises via `Prf.impE`, and binds the resulting derivation to `name`.
-/

open Lean

/-- `ipra_specialize h at t as name (with [p₁, …])? (using [l₁, …])?`: instantiate a universally
quantified derivation `h` at `t`, normalize, discharge premises `[p₁, …]`, and bind to `name`. -/
syntax "ipra_specialize " term " at " term " as " ident
  (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_specialize $h at $t as $name $[with [$ps,*]]? $[using [$ls,*]]?) => do
    let extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
      match ls with | some ls => ls.getElems | none => #[]
    let premises : Array Term :=
      match ps with | some ps => ps.getElems | none => #[]
    if premises.isEmpty then
      `(tactic|
        (have $name := LeanProofs.ConciseIPRA.Prf.allE $t $h
         simp (config := { failIfUnchanged := false }) [LeanProofs.ConciseIPRA.Syn.inst_zero,
           LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*] at $name:ident))
    else
      let mut result : Term := name
      for p in premises do
        result ← `(term| LeanProofs.ConciseIPRA.Prf.impE $result $p)
      `(tactic|
        (have $name := LeanProofs.ConciseIPRA.Prf.allE $t $h
         simp (config := { failIfUnchanged := false }) [LeanProofs.ConciseIPRA.Syn.inst_zero,
           LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*] at $name:ident
         replace $name := $result))
