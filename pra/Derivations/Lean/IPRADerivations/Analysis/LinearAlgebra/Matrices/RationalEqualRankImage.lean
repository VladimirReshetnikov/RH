import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZero

/-! # Equal rank and inclusion of column spaces

For nested idempotents the difference has rank zero when the ranks agree.
Apply this to the two orthogonal projectors for a common positive metric.
The column counts need not agree. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalIdempotentBasis (rank trace)
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj orthProjector_absorb_right_of_left)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m X Y r s : PTm n}

namespace RationalTensorPower

theorem eq_of_nested_rank {A C : PTm n} (h : Γ ⊢[PRAAx] nested A C m)
    (e : Γ ⊢[PRAAx] rank A m ≐ rank C m) : Γ ⊢[PRAAx] matEq A C m m := by
  have le' := le_congr e.eqSymm (.eqRefl _) (le_refl (rank C m))
  exact RationalMatrixTraceAndProjectors.matEq_of_matSub_zero
    (zero_of_selected_rank (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m)
      ((rank_difference h).eqTrans le'))

#print axioms eq_of_nested_rank

end RationalTensorPower

namespace RationalIndependentColumns

private theorem projector_rank (X r : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] rank (selectedProjector G X m r) m ≐ selectedRank G X m r := by
  have p := selected_projector G X m r gs gp
  exact natCode_inj (RationalDivision.rationalEq_of_eq
    ((trace p.andE₁.andE₁).eqSymm.eqTrans p.andE₂.andE₁))

theorem selectedProjector_eq_of_rank
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (fix : Γ ⊢[PRAAx] matEq (matMul (selectedProjector G Y m s) X m m r) X m r)
    (e : Γ ⊢[PRAAx] selectedRank G X m r ≐ selectedRank G Y m s) :
    Γ ⊢[PRAAx] matEq (selectedProjector G X m r) (selectedProjector G Y m s) m m := by
  have inner := (selected_projector G X m r gs gp).andE₁
  have outer := (selected_projector G Y m s gs gp).andE₁
  have left := fixes_selected G _ X m r gs gp fix
  have right := orthProjector_absorb_right_of_left G _ _ m gs gp outer inner left
  exact matEq_symm (RationalTensorPower.eq_of_nested_rank
    (.andI outer.andE₁ (.andI inner.andE₁ (.andI left right)))
    ((projector_rank Y s gs gp).eqTrans (e.eqSymm.eqTrans (projector_rank X r gs gp).eqSymm)))

theorem fixes_of_equal_rank
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (fix : Γ ⊢[PRAAx] matEq (matMul (selectedProjector G Y m s) X m m r) X m r)
    (e : Γ ⊢[PRAAx] selectedRank G X m r ≐ selectedRank G Y m s) :
    Γ ⊢[PRAAx] matEq (matMul (selectedProjector G X m r) Y m m s) Y m s :=
  matEq_trans (matMul_congr_left Y m m s (selectedProjector_eq_of_rank gs gp fix e))
    (selected_projector G Y m s gs gp).andE₂.andE₂

#print axioms selectedProjector_eq_of_rank
#print axioms fixes_of_equal_rank

end RationalIndependentColumns
end LeanProofs.IPRA.Analysis
