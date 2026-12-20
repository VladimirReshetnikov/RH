import ConciseIPRA.Deduction

/-- Compose two or more derivations in the order written.
`ipra_chain [p, q, r]` expands to `Prf.eqTrans p (Prf.eqTrans q r)`.
Supply a different transitivity lemma for another relation, for example
`refine ipra_chain le_trans [p, ?_, r]` to leave the middle inequality as a goal. -/
syntax "ipra_chain " (ident)? " [" term ", " term,+ "]" : term

macro_rules
  | `(ipra_chain $[$op:ident]? [$first, $rest,*]) => do
    let step : Lean.Term ← match op with
      | some id => pure id
      | none => `(LeanProofs.ConciseIPRA.Prf.eqTrans)
    let last :: prev := (first :: rest.getElems.toList).reverse | Lean.Macro.throwUnsupported
    let mut proof := last
    for p in prev do
      proof ← `($step $p $proof)
    return proof
