import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCongruence

/-! # Identity coordinates on a full column rank frame

The selected projection and its integral section are now square.
Their determinant magnitudes are one. This computes the index of
the coordinates in the frame, leaving the index of the frame in
its saturation untouched. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalIntegralBlocks (inversePair subst_inversePair)
open RationalIntegralPlane (pair_magnitude)
open RationalIntegralProjection (rank selected sectionOf)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B d a : PTm n}

theorem identity_column_index (size : Γ ⊢[PRAAx] rank B d a ≐ a) :
    Γ ⊢[PRAAx] columnIndex B (identityMat a) d a a ≐ one := by
  let P := RationalIntegralProjection.map B d a
  let H := sectionOf B d a
  have data := selected (Γ := Γ) B d a
  unfold RationalIntegralProjection.projection at data
  ipra_rw [size] at data using [RationalIntegralBlocks.subst_integerRect,subst_matEq,subst_matMul,
    subst_identityMat]
  have inv : Γ ⊢[PRAAx] inversePair P H a :=
    .andI data.andE₁ (.andI data.andE₂.andE₁ data.andE₂.andE₂.andE₁)
  have eq := determinant_code_eq (matMul_id_right (Γ := Γ) P a a)
  unfold columnIndex
  ipra_rw [eq] using [subst_magnitude]
  exact pair_magnitude inv

#print axioms identity_column_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
