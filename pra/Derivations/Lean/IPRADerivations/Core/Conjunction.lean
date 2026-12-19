import ConciseIPRA.Deduction

/-- `ipra_and [a, b, c]` expands to `Prf.andI a (Prf.andI b c)`.
Each entry proves one conjunct, which can itself be a conjunction.
Use `refine ipra_and [a, ?_, c]` to leave an entry as a goal. -/
macro "ipra_and " "[" h:term ", " hs:term,+ "]" : term => do
  let last :: rest := (h :: hs.getElems.toList).reverse | Lean.Macro.throwUnsupported
  let mut proof := last
  for p in rest do
    proof ← `(LeanProofs.ConciseIPRA.Prf.andI $p $proof)
  return proof
