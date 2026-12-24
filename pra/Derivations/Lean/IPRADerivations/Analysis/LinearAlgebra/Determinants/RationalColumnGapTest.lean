import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalCenteredDeterminant
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Testing column gaps one cell at a time in an arithmetic model -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnDifference

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (subst_bounded)
open RationalArgmin (rationalLE)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (bounded_abs_iff subst_embed)

theorem gaps_of_cells {M : PRAModel} {x : M.V} {S b r J : PTm 1}
    (rows : ∀ i j, lt i b ∈ theory M x → lt j r ∈ theory M x →
      rationalLE (scalarAbs (subtract (cell S i j) (cell S i zero))) (fraction J one) ∈ theory M x) :
    gaps S b r J ∈ theory M x := by
  have cols : Fm.all (lt (var 0) (Syn.shift r) ⟶
      gap (Syn.shift S) (Syn.shift b) (var 0) (Syn.shift J)) ∈ theory M x := by
    rw [gap, bounded_pair_iff M x]
    case q => exact trivial
    simp only [subst_bounded, subst_embed, subst_subtract, subst_cell, Syn.subst_var, Syn.up_zero,
      Syn.inst_zero, Syn.subst_up_shift, Syn.subst_inst_shift, one, PTm.subst_succ, PTm.subst_zero]
    intro j i hj hi
    ipra_derive [h := rows i j hi hj]
    exact (bounded_abs_iff _ _ (le_refl one)).iffMpr h
  ipra_derive [cols]
  exact .allImpI (.impI (cols.allOpen.wk.impE Prf.hyp0).wk)

#print axioms gaps_of_cells

end LeanProofs.IPRA.Analysis.RationalColumnDifference
