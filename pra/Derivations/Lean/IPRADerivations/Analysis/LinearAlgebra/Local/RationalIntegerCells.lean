import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Integral matrices from individual denominator tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalSupMetric (denominatorOf subst_denominatorOf)

theorem integer_of_cells {M : PRAModel} {x : M.V} {A r s : PTm 1}
    (cells : ∀ i j, lt i r ∈ theory M x → lt j s ∈ theory M x →
      (denominatorOf (cell A i j) ≐ one) ∈ theory M x) :
    integerRect A r s ∈ theory M x := by
  rw [integerRect,integerRow,bounded_pair_iff M x]
  case q => exact trivial
  simpa only [Fm.subst_eq,subst_denominatorOf,subst_cell,Syn.subst_var,Syn.up_zero,Syn.inst_zero,
    Syn.subst_up_shift,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using cells

#print axioms integer_of_cells

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
