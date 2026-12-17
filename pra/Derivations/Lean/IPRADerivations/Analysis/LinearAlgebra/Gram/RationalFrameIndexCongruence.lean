import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIndexPresentation

/-! # Rank and saturation index of equal integral matrices

Use the split integral presentation of one matrix to read the index
of the other. Neither presentation has to be of full column rank. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open PairedDiscriminants (subst_magnitude)
open RationalCommonIndex (frameIndex)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank selected subst_rank)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B L d m : PTm n}

namespace RationalCommonIndex

ipra_subst frameIndex [subst_magnitude,subst_determinant,RationalFrameIndex.subst_change,subst_rank]

end RationalCommonIndex

namespace RationalFrameIndex

theorem index_congr_matEq (il : Γ ⊢[PRAAx] integerRect L d m)
    (ib : Γ ⊢[PRAAx] integerRect B d m) (eq : Γ ⊢[PRAAx] matEq L B d m) :
    Γ ⊢[PRAAx] rank L d m ≐ rank B d m ⋏ frameIndex L d m ≐ frameIndex B d m := by
  ipra_rcases split_basis (Γ := Γ) (.eqRefl (rank B d m)) as ⟨ik,ir,left⟩
  ipra_rcases spec ib as ⟨ia,nz,_,cols,_⟩
  have sel := selected (Γ := Γ) B d m
  unfold RationalIntegralProjection.projection at sel
  ipra_rcases sel as ⟨ij,iv,split,span⟩
  exact presentation_index il ik ir ia ij iv left split nz
    (matEq_trans (matMul_congr_left _ _ _ _ cols) (matEq_trans span (matEq_symm eq)))

#print axioms index_congr_matEq

end RationalFrameIndex
end LeanProofs.IPRA.Analysis
