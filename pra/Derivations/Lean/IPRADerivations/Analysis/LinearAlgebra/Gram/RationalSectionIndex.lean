import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedRows

/-! # The lattice factor in an integral section determinant

For the pairing rows of a full column family, the section determinant
has exactly two factors. The lattice index is unchanged when a split
summand is adjoined. The second factor pairs the saturated family
against the selected section. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (pairRows)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDualRetraction (integer_transpose)
open RationalFrameIndex (adjoin_index)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_hcat)
open RationalIntegralProjection (rank)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J Y U R b a k : PTm n}

theorem section_index (ij : Γ ⊢[PRAAx] integerMatrix J b)
    (iy : Γ ⊢[PRAAx] integerRect Y b a)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet (pairRows J Y b a) a b)) :
    let B := pairRows J Y b a
    let t := sectionPair B J Y a b a
    Γ ⊢[PRAAx] rank Y b a ≐ a ⋏ le one t ⋏ frameIndex Y b a*t ≐ magnitude (sectionDet B a b) := by
  intro B t
  have rows := matEq_symm (matMul_congr_left J a b b
    (transpose_congr_matEq (matMul_id_right (Γ := Γ) Y b a)))
  have full := frame_rank_of_width rows nz (le_refl a)
  have im := integer_mul (integer_mul (integer_transpose iy) ij) (integral_section nz)
  have den := determinant_denominator_one _ a im
  ipra_rcases section_product_exact iy (integer_identity a) ij full rows nz as ⟨pos,eq⟩
  have drop := (congrMul (.eqRefl (frameIndex Y b a)) (identity_column_index full)).eqTrans
    (Common.mul_one_right _)
  have simple := (congrMul (congrMul drop (.eqRefl t)) den).eqTrans (Common.mul_one_right _)
  exact .andI full (.andI pos (simple.eqSymm.eqTrans eq))

theorem joined_section_index (ij : Γ ⊢[PRAAx] integerMatrix J b)
    (iu : Γ ⊢[PRAAx] integerRect U b k) (ir : Γ ⊢[PRAAx] integerRect R k b)
    (iy : Γ ⊢[PRAAx] integerRect Y b a)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (ry : Γ ⊢[PRAAx] matEq (matMul R Y k b a) (zeroMat k a) k a) :
    let X := hcatMat U Y b k a
    let B := pairRows J X b (k+a)
    let t := sectionPair B J X (k+a) b (k+a)
    (Γ ⊢[PRAAx] nonzero (sectionDet B (k+a) b)) →
    (Γ ⊢[PRAAx] rank Y b a ≐ a ⋏ le one t ⋏
      frameIndex Y b a*t ≐ magnitude (sectionDet B (k+a) b)) := by
  intro X B t nz
  ipra_rcases section_index ij (integer_hcat iu iy) nz as ⟨full,pos,eq⟩
  ipra_rcases adjoin_index iu ir iy ru ry as ⟨size,idx⟩
  exact .andI (add_left_cancel (size.eqSymm.eqTrans full))
    (.andI pos ((congrMul idx.eqSymm (.eqRefl t)).eqTrans eq))

#print axioms section_index
#print axioms joined_section_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
