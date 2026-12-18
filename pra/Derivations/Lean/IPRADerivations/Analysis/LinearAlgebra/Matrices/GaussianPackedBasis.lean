import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFourCopyBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCopyCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedRestriction

/-! # Exact isometric basis for a coordinate cut with repeated blocks

Under an enumeration of its support the cut consists of C groups of four
identical blocks. Group the last index into fours, construct a rational
isometry in those coordinates and extend its rows by zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open RationalCoordinateProjection (columns cut covered included repeatedEntries restriction_projector
  rows_columns restriction_packed subst_columns)
open RationalIsometricFactor (pack_columns)
open RationalKroneckerProduct (matKron subst_matKron projector_of_copies)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul subst_matMul matEq_trans matEq_symm)
open RationalMetricTraceInequalities (orthProjector)
open RationalQuaternion (fourColumns subst_fourColumns four_columns)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q w : PTm 2} {A L h C N z t : PTm n}

def packetKernel (L h C : PTm n) := matKron L (identityMat C) h h C C

def packedWidth (L h C : PTm n) := fourWidth (packetKernel L h C) (h*C)

def packedBasis (p : PTm 2) (L h C N z : PTm n) :=
  let J := (h*C)*num 4
  let s := packedWidth L h C
  matrix (matMul (columns p J N z) (fourColumns (packetKernel L h C) (h*C)) N J s) N s

ipra_subst packetKernel [subst_matKron,subst_identityMat]
ipra_subst packedWidth [subst_fourWidth,subst_packetKernel]
ipra_subst packedBasis [subst_matrix,subst_matMul,subst_columns,subst_packedWidth,subst_fourColumns,
  subst_packetKernel]

theorem packed_basis (he : Γ ⊢[PRAAx] embeds p q ((h*C)*num 4) N z)
    (out : Γ ⊢[PRAAx] included w p ((h*C)*num 4) t z)
    (back : Γ ⊢[PRAAx] covered w p q ((h*C)*num 4) N t z)
    (rep : Γ ⊢[PRAAx] repeatedEntries p A L h (C*num 4) z)
    (proj : Γ ⊢[PRAAx] orthProjector (identityMat N) (cut (sgB w) A N t) N) :
    let W := packedBasis p L h C N z
    let s := packedWidth L h C
    Γ ⊢[PRAAx] columnGram W N s ⋏ rangeKernel W (cut (sgB w) A N t) N s := by
  have cutProj := restriction_projector he out back proj
  have eq := restriction_packed he rep
  have r := projector_of_copies (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
    cutProj.andE₁ cutProj.andE₂.andE₁ eq
  have v := four_columns r.andE₁ r.andE₂
  have res := pack_columns (rows_columns he) cutProj.andE₂.andE₂ v.andE₁
    (matEq_trans v.andE₂ (matEq_symm eq))
  exact .andI (columnGram_of_real res.andE₁) (rangeKernel_of_real res.andE₂)

#print axioms packed_basis

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
