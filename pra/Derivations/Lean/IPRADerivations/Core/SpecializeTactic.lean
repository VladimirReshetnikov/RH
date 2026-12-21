import IPRADerivations.Core.BinderTactics

/-!
# Named specialization for object-language derivations

A sibling to the goal-closing `ipra_elim`: `ipra_specialize h at t as name [with [...]] [using [...]]`
instantiates a universally quantified derivation `h` at `t`, simplifies the substituted formula with
`Syn.inst_zero`, `Syn.subst_inst_shift`, and any supplied lemmas, discharges explicitly supplied
object-language premises via `Prf.impE`, and binds the resulting derivation to `name`.
-/

/-- `ipra_specialize h at t as name (with [p₁, …])? (using [l₁, …])?`: instantiate a universally
quantified derivation `h` at `t`, normalize, discharge premises `[p₁, …]`, and bind to `name`. -/
syntax "ipra_specialize " term " at " term " as " ident
  (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_specialize $h at $t as $name $[with [$ps,*]]? $[using [$ls,*]]?) => do
    LeanProofs.IPRA.BinderTactics.mkSpecialization h t name
      ((ps.map (·.getElems)).getD #[]) ((ls.map (·.getElems)).getD #[])
