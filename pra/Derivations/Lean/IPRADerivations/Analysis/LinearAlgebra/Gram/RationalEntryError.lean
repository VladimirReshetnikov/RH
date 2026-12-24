import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixMagnitude
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Entry bounds and errors from individual matrix cells

The embedded entry bound visits columns first, whereas the difference
bound visits rows first. Both can be supplied in row, column order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixMagnitude

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalMetric (subst_bounded)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDivision (subtract subst_subtract)
open RationalEmbeddedLength (column entries)
open RationalGaussianEmbedding (bounded_abs_iff subst_embed)

variable {M : PRAModel} {x : M.V} {R C A B K E : PTm 1}

theorem entries_of_cells (cells : ∀ i j, lt i R ∈ theory M x → lt j C ∈ theory M x →
    rationalLE (scalarAbs (cell A i j)) (fraction K one) ∈ theory M x) :
    entries A R C K ∈ theory M x := by
  rw [entries,column,bounded_pair_iff M x]
  case q => exact trivial
  simp only [subst_bounded,subst_embed,subst_cell,Syn.subst_var,Syn.up_zero,Syn.inst_zero,
    Syn.subst_up_shift,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero]
  intro j i hj hi
  ipra_derive [h := cells i j hi hj]
  exact (bounded_abs_iff _ _ (le_refl one)).iffMpr h

theorem error_of_cells (cells : ∀ i j, lt i R ∈ theory M x → lt j C ∈ theory M x →
    rationalLE (scalarAbs (subtract (cell A i j) (cell B i j))) E ∈ theory M x) :
    error A B R C E ∈ theory M x := by
  rw [error,rowError,bounded_pair_iff M x]
  case q => exact trivial
  simpa only [subst_rationalLE,subst_scalarAbs,subst_subtract,subst_cell,Syn.subst_var,Syn.up_zero,
    Syn.inst_zero,Syn.subst_up_shift,Syn.subst_inst_shift] using cells

#print axioms entries_of_cells
#print axioms error_of_cells

end LeanProofs.IPRA.Analysis.RationalMatrixMagnitude
