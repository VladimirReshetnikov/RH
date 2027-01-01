import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelUpdate
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelValues
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Foundations.SequenceEntries

/-! # Factoring arbitrary samples through grouped matrices

A single assignment to the coordinate labels determines one matrix per
group. Copying those matrices to the assigned columns recovers the full
list of evaluated matrices and hence every retained filling value. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y : PTm n} {g : PTm 2}

theorem labelled_group_matrices (w : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] matrices (labelled g D E d M y) w d ≐ byGroup g (groupEvaluations E w M) d y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_covers,subst_assignedDimensions,subst_labelled,
    subst_matrices,subst_byGroup,subst_groupEvaluations]
  exact (labelled_group _ c h hk).eqTrans (byGroup_at g _ _ hk).eqSymm

theorem labelled_group_values (w : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] same (samples L w d) (vector D (byGroup g (groupEvaluations E w M) d y) d)
      (retainedFillingCount D d) one := by
  dsimp only [samples]
  ipra_rw [labelled_group_matrices w c h] using [SpreadMatrixTrace.subst_same,subst_vector]
  unfold same row
  ipra_enter [hi,hj] using [subst_labelled,subst_vector,subst_byGroup,subst_groupEvaluations,
    subst_retainedFillingCount,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact labelled_vector g _ _ _ _ hi

#print axioms labelled_group_matrices
#print axioms labelled_group_values

end LeanProofs.IPRA.Analysis.GaussianFillingAction
