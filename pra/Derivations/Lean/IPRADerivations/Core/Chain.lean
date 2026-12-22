import ConciseIPRA.Deduction

/-- Compose two or more derivations in the order written.
`ipra_chain [p, ← q, r]` expands to `Prf.eqTrans p (Prf.eqTrans (Prf.eqSymm q) r)`.
Supply a transitivity lemma for another relation, for example
`refine ipra_chain le_trans [p, ?_, r]` to leave the middle inequality as a goal.
For a symmetric relation supply both rules, as in
`ipra_chain matEq_trans with matEq_symm [← p, q, ← r]`. -/
syntax "ipra_chain " (ident)? (" with " ident)?
  " [" Lean.Parser.Tactic.rwRule ", " Lean.Parser.Tactic.rwRule,+ "]" : term

macro_rules
  | `(ipra_chain $[$op:ident]? $[with $rev:ident]? [$first, $rest,*]) => do
    let step : Lean.Term ← match op with
      | some id => pure id
      | none => `(LeanProofs.ConciseIPRA.Prf.eqTrans)
    let mut steps : List Lean.Term := []
    for rule in first :: rest.getElems.toList do
      let pf : Lean.Term ← match rule with
        | `(Lean.Parser.Tactic.rwRule| $p:term) => pure p
        | `(Lean.Parser.Tactic.rwRule| ← $p:term) =>
          match rev, op with
          | some symm, _ => `($symm:ident $p)
          | none, none => `(LeanProofs.ConciseIPRA.Prf.eqSymm $p)
          | none, some _ =>
            Lean.Macro.throwErrorAt rule "Add `with <symmetry lemma>` to reverse a step in this chain."
        | _ => Lean.Macro.throwUnsupported
      steps := pf :: steps
    let last :: prev := steps | Lean.Macro.throwUnsupported
    let mut proof := last
    for p in prev do
      proof ← `($step $p $proof)
    return proof
