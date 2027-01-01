import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError
import IPRADerivations.Analysis.Polynomials.Horner.RationalColumnSumError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGrid
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Polynomial approximation of an entire lift sum

One list of columns serves all generator labels. Its length parameter
counts ordered paths, even when several paths have the same endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFubini (rowBody row_entry subst_row)
open GaussianRationalMetric (subst_distanceBounded)
open RationalConstantEvaluation (evaluated evaluated_at sumColumns sumPrecision termsClose sum_error)
open TerminalLiftResidual (close close_at)
open TerminalLiftTuple (count)

variable {M : PRAModel} {z : M.V} (s : Program) (x k H P N m w D : PTm 1)

theorem polynomial_sum (gen : Generated M z) (hm : le one m ∈ theory M z) (hd : le one D ∈ theory M z)
    (width : (s.width x k ≐ N) ∈ theory M z) (paths : (count s.radix x k ≐ P) ∈ theory M z)
    (h : ∀ p, lt p P ∈ theory M z →
      close (evaluated (entry H p) N m w) (s.value x p k) N zero zero one (sumPrecision P D) ∈ theory M z) :
    close (evaluated (sumColumns H P N m) N m w) (s.sum x k) N zero zero one D ∈ theory M z := by
  unfold close
  ipra_model_enter gen [l,hl] using [one,PTm.subst_zero,PTm.subst_succ,subst_distanceBounded,subst_cell]
  have pts : termsClose (rowBody s.finalCell) H P m w l (pairT l (pairT x k)) (sumPrecision P D)
      ∈ theory M z := by
    unfold termsClose
    ipra_model_enter gen [p,hp] using [one,PTm.subst_zero,PTm.subst_succ,subst_distanceBounded,
      RationalConstantEvaluation.subst_value,subst_entry,subst_inst2]
    ipra_derive [hl,pt := h p hp]
    have err := close_at pt hl
    exact distance_congr (evaluated_at (entry H p) m w hl)
      ((row_entry s.finalCell l p _).eqTrans (s.final_at x k l p)).eqSymm (.eqRefl _) (.eqRefl _) err
  ipra_derive [hm,hd,width,paths,hl,pts]
  have lo := le_congr (.eqRefl _) width.eqSymm hl
  have read := s.sum_at x k l lo
  ipra_rw [paths] at read using [subst_row]
  exact distance_congr (evaluated_at _ _ _ hl).eqSymm read.eqSymm (.eqRefl _) (.eqRefl _) (sum_error hm hd hl pts)

#print axioms polynomial_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
