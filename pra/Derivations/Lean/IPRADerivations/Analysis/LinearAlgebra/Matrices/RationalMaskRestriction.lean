import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIsometricPacking

/-! # Restricting a symmetric projector to the support of a coordinate cut -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open RationalMatrixAlgebra
open RationalIndependentColumns (idempotent)
open RationalMetricTraceInequalities (orthProjector)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)
open RationalIsometricFactor (compressed_projector expand_projector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w p q : PTm 2} {A J N t z : PTm n}

theorem restriction_projector (he : Γ ⊢[PRAAx] embeds p q J N z)
    (out : Γ ⊢[PRAAx] included w p J t z) (back : Γ ⊢[PRAAx] covered w p q J N t z)
    (proj : Γ ⊢[PRAAx] orthProjector (identityMat N) (cut (sgB w) A N t) N) :
    let B := restriction p A J N z
    Γ ⊢[PRAAx] symmetric B J ⋏ idempotent B J ⋏
      matEq (matMul (matMul (columns p J N z) B N J J) (rows p J N z) N J N)
        (cut (sgB w) A N t) N N := by
  let S := rows p J N z
  let T := columns p J N z
  let M := mask (sgB w) N t
  let K := cut (sgB w) A N t
  let B := restriction p A J N z
  have hs : Γ ⊢[PRAAx] symmetric K N :=
    symmetric_of_matEq_transpose (matEq_trans (matEq_symm (matMul_id_right _ _ _))
      (matEq_trans (matEq_symm proj.andE₂) (matMul_id_left _ _ _)))
  have im := columns_rows he out back
  have act : Γ ⊢[PRAAx] matEq (matMul B S J J N) (matMul S K J N N) J N :=
    matEq_trans (matMul_assoc (matMul S A J N N) T S J N J N)
      (matEq_trans (matMul_congr_right _ _ _ _ im) (matMul_assoc S A M J N N N))
  have supp : Γ ⊢[PRAAx] matEq (matMul K (matMul T S N J N) N N N) K N N :=
    matEq_trans (matMul_congr_right K N N N im)
      (matEq_trans (matMul_assoc A M M N N N N)
        (matMul_congr_right A N N N (mask_orthogonal (sign_indicator w N t)).andE₁))
  have h := compressed_projector hs proj.andE₁ (rows_columns he) act
  exact .andI h.andE₁ (.andI h.andE₂ (expand_projector hs h.andE₁ supp act))

#print axioms restriction_projector

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
