import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageStability

/-! # A range criterion for an adjoint

Suppose P preserves im E and commutes with Tᵢ. If the adjoint of R
takes values in im E and Tᵢ sends this image of the adjoint into V,
then the residual columns certify agreement with the projected map. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (commutes commute_difference)
open RationalInnerInverse (inImage of_factor image_right image_apply image_zero stable_complement)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram metricComplementProjector
  metricAdjoint metricAdjoint_eq_of_self_adjoint metricComplement_mul_V)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V E T m k d N i R D : PTm n}

theorem columns_of_adjoint (R : PTm n) (hn : Γ ⊢[PRAAx] nonzero (determinant H m)) :
    Γ ⊢[PRAAx] matEq (rowColumns H R m m)
      (matMul (metricAdjoint H R m) (ratInv H m) m m m) m m := by
  let A := rowColumns H R m m
  exact matEq_symm (matEq_trans (matMul_assoc A H _ m m m m)
    (matEq_trans (matMul_congr_right A m m m (ratInv_mul_right H m hn)) (matMul_id_right A m m)))

theorem residual_of_adjoint
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (hi : Γ ⊢[PRAAx] lt i N)
    (stable : Γ ⊢[PRAAx] inImage E (matMul (metricProjector H V m k) E m m d) m d d)
    (comm : Γ ⊢[PRAAx] commutes (entry T i) (metricProjector H V m k) m)
    (adj : Γ ⊢[PRAAx] matEq (metricAdjoint H R m) D m m)
    (range : Γ ⊢[PRAAx] inImage E D m d m)
    (to_target : Γ ⊢[PRAAx] inImage V (matMul (entry T i) D m m m) m k m) :
    Γ ⊢[PRAAx] residualTest H V E T m k d m N R m i := by
  let Q := metricComplementProjector H V m k
  let U := rowColumns H R m m
  let S := entry T i
  let J := ratInv H m
  have split := matEq_trans (columns_of_adjoint R hn) (matMul_congr_left J m m m adj)
  have e := of_factor (matEq_trans split (image_right J m range))
  have v := of_factor (matEq_trans (matMul_congr_right S m m m split)
    (matEq_trans (matEq_symm (matMul_assoc S D J m m m m)) (image_right J m to_target)))
  have z := image_zero (metricComplement_mul_V _ _ _ _ nz) v
  refine .andI hi (.andI (image_apply (stable_complement stable) e) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc S Q U m m m m))
    (matEq_trans (matMul_congr_left U m m m (commute_difference comm))
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _) z))

theorem residual_of_self_adjoint
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (hi : Γ ⊢[PRAAx] lt i N)
    (stable : Γ ⊢[PRAAx] inImage E (matMul (metricProjector H V m k) E m m d) m d d)
    (comm : Γ ⊢[PRAAx] commutes (entry T i) (metricProjector H V m k) m)
    (adj : Γ ⊢[PRAAx] matEq (matMul H R m m m) (matMul (transpose R m m) H m m m) m m)
    (range : Γ ⊢[PRAAx] inImage E R m d m)
    (to_target : Γ ⊢[PRAAx] inImage V (matMul (entry T i) R m m m) m k m) :
    Γ ⊢[PRAAx] residualTest H V E T m k d m N R m i :=
  residual_of_adjoint hn nz hi stable comm (metricAdjoint_eq_of_self_adjoint H R m hn adj)
    range to_target

#print axioms columns_of_adjoint
#print axioms residual_of_adjoint
#print axioms residual_of_self_adjoint

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
