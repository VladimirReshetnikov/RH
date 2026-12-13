import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySearch

/-! Choose a scale still above every primitive recursive function of the query, while fitting a prescribed two-variable cost at every earlier index. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

theorem AboveQuery.predecessor (ha : AboveQuery M x A) : AboveQuery M x (pred A) := by
  refine ha.inverse (succ (var 0)) ?_
  have use := prepend ha.positive (by simp [Uses] : Uses (theory M x) [])
  have pos := Common.pos_of_one_le (item use 0)
  exact close (maximal M x) use (le_congr (.eqRefl A) pos (le_refl A))

def stageBelow (f : PTm 2) (A : PTm 1) := pred (crossing f A query)

theorem AboveQuery.crossing_above (ha : AboveQuery M x A) (f : PTm 2) :
    AboveQuery M x (crossing f A query) := by
  refine ha.inverse (expenseBody f) ?_
  exact close (maximal M x) (by simp [Uses] : Uses (theory M x) []) (reaches f A query).andE₁

theorem AboveQuery.reduced (ha : AboveQuery M x A) (f : PTm 2) :
    AboveQuery M x (stageBelow f A) :=
  (ha.crossing_above f).predecessor

theorem stage_price (f : PTm 2) (ha : Γ ⊢[PRAAx] le one (crossing f A query)) :
    Γ ⊢[PRAAx] lt (stageBelow f A + inst2 f (stageBelow f A) query) A :=
  before f A query _ (Common.pred_lt (Common.pos_of_one_le ha))

theorem AboveQuery.price (ha : AboveQuery M x A) (f : PTm 2) :
    lt (stageBelow f A + inst2 f (stageBelow f A) query) A ∈ theory M x := by
  have empty : Uses (theory M x) [] := by simp [Uses]
  have pos := (ha.crossing_above f).positive
  exact close (maximal M x) (prepend pos empty) (stage_price f .hyp0)

theorem AboveQuery.prefix (ha : AboveQuery M x A) (f : PTm 2) (i : PTm 1)
    (hi : le i (stageBelow f A) ∈ theory M x) :
    lt (i + inst2 f i query) A ∈ theory M x := by
  have empty : Uses (theory M x) [] := by simp [Uses]
  have pos := (ha.crossing_above f).positive
  have use := prepend hi (prepend pos empty)
  have ht := Common.pred_lt (Common.pos_of_one_le (item use 1))
  exact close (maximal M x) use (before f A query i (lt_of_le_of_lt (item use 0) ht))

#print axioms AboveQuery.predecessor
#print axioms AboveQuery.crossing_above
#print axioms AboveQuery.reduced
#print axioms stage_price
#print axioms AboveQuery.price
#print axioms AboveQuery.prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
