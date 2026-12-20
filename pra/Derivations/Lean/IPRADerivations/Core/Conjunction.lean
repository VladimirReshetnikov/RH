import IPRADerivations.Core.Chain

/-- `ipra_and [a, b, c]` expands to `Prf.andI a (Prf.andI b c)`.
Each entry proves one conjunct, which can itself be a conjunction.
Use `refine ipra_and [a, ?_, c]` to leave an entry as a goal. -/
macro "ipra_and " "[" h:term ", " hs:term,+ "]" : term =>
  `(ipra_chain LeanProofs.ConciseIPRA.Prf.andI [$h, $hs,*])
