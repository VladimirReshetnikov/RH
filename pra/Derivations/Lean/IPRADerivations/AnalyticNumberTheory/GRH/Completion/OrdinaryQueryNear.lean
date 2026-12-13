import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySupply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRanks

/-! Even the near scale exceeds every unary bound on the query. The exponent in the root extraction can depend on the query. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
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
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalNearScale (nearExponent atNear cofinal_guards)
open PrimeRemainderCofinalPrincipalLevel (farCutoff cofinal_cutoff_bounds)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank fieldExponent)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

theorem AboveQuery.root (h : AboveQuery M x A) (e : PTm 1)
    (hb : le A (pw B (queryBound e)) ∈ theory M x) : AboveQuery M x B := by
  refine h.inverse (pw (var 0) (scalarAt e (var 1))) ?_
  simp only [inst2,pw,subst_ap2,scalarAt,queryBound,query,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] at hb ⊢
  exact hb

def nearSize (r : Request) (t : PTm 1) :=
  (atNear r.movingInputs cutoffCoordinate (movingOrder t)).geometry.scale

theorem dominates.near (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    AboveQuery M x (nearSize r r.tailOrder) := by
  intro r
  let t := r.tailOrder
  have use := prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) [])
  have bounds := cofinal_guards _ _ _ (le_trans (le_add_right _ _) (r.supply_large t))
  refine h.cutoff.root (succ (nearExponent (RHContourQuery.lift (two*t)))) ?_
  simp only [queryBound,scalarAt,nearExponent,PTm.subst_succ,PTm.subst_add,PTm.subst_mul,
    PTm.subst_num]
  exact close (maximal M x) use (le_of_lt bounds.andE₁.andE₂)

#print axioms AboveQuery.root
#print axioms dominates.near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
