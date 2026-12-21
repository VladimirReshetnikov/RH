import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.SequentMeta

/-! # Cyclic products under the rational matrix trace

An `m × k` matrix times a `k × m` matrix has the same trace as the
reversed product, even when `m` and `k` differ. Try each cyclic rotation
of the left product. At each cut, compare the products using `ipra_mat_mul`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.MatrixTraceTactic

open_ipra
open RationalMatrixAlgebra (matMul matMul_assoc)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C m k r x : PTm n}

private theorem expose
    (h : Γ ⊢[PRAAx] matTrace (matMul A (matMul B C k r m) m k m) m ≐ x) :
    Γ ⊢[PRAAx] matTrace (matMul (matMul A B m k r) C m r m) m ≐ x :=
  (matTrace_congr_matEq (matMul_assoc A B C m k r m)).eqTrans h

private theorem cycle
    (h : Γ ⊢[PRAAx] matTrace (matMul B A k m k) k ≐ x) :
    Γ ⊢[PRAAx] matTrace (matMul A B m k m) m ≐ x :=
  (matTrace_mul_cyclic A B m k).eqTrans h

open Lean Elab Tactic

-- Only explicit matrix products supply cuts. Keep entry programs opaque.
private partial def factors (e : Expr) : Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``matMul 6 then
    let args := e.getAppArgs
    factors args[1]! + factors args[2]!
  else 1

private partial def leftDepth (e : Expr) : Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``matMul 6 then leftDepth e.getAppArgs[1]! + 1 else 0

private def readTraces : TacticM (Expr × Expr × Expr) := withMainContext do
  let (_, _, goal) ← SequentMeta.parsePrfGoal (← getMainGoal)
  let some (lhs, rhs) := SequentMeta.matchFmEq? goal
    | throwError "expected an equality of matrix traces"
  let lhs := (← SequentMeta.zetaReduceFast lhs).consumeMData
  let rhs := (← SequentMeta.zetaReduceFast rhs).consumeMData
  unless lhs.isAppOfArity ``matTrace 3 && rhs.isAppOfArity ``matTrace 3 do
    throwError "expected matTrace on both sides, unfold surrounding definitions first"
  return (lhs.getAppArgs[1]!, lhs.getAppArgs[2]!, rhs.getAppArgs[2]!)

/-- Prove `tr(A B C) = tr(B C A)` and cyclic variants for compatible
rectangular products. Optional rules have the same orientation as in
`ipra_mat_mul`. Unfold abbreviations hiding the factors before calling it. -/
syntax "ipra_mat_trace" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_mat_trace $[[$hs,*]]?) => focus do
    let finish ← `(tactic| (with_reducible apply matTrace_congr_matEq; ipra_mat_mul $[[$hs,*]]?))
    let (product, _, _) ← readTraces
    for _ in [1:factors product] do
      let (lhs, m, k) ← readTraces
      if ← withMainContext (SequentMeta.isDefEqFast m k) then
        evalTactic (← `(tactic| first | $finish:tactic | skip))
        if (← getUnsolvedGoals).isEmpty then return
      -- Reassociate just the left branch until its first factor is exposed.
      for _ in [1:leftDepth lhs] do
        evalTactic (← `(tactic| with_reducible apply expose))
      evalTactic (← `(tactic| with_reducible apply cycle))
    evalTactic finish

end LeanProofs.IPRA.Analysis.MatrixTraceTactic
