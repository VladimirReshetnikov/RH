import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Difference of two isometries modulo their equalizer

The first isometry takes Y − W to (U − V) Y. This gives an explicit
left inverse for the difference. Every column in the equalizer is
orthogonal to Y − W for the source metric. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V Y W a b m : PTm n}

theorem difference_left_inverse (L : PTm n)
    (hw : Γ ⊢[PRAAx] matEq (matMul U W a b m) (matMul V Y a b m) a m)
    (left : Γ ⊢[PRAAx] matEq (matMul L (matMul (matSub U V a b) Y a b m) m a m)
      (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L U m a b) (matSub Y W b m) m b m)
      (identityMat m) m m := by
  have image := matEq_trans (matMul_sub_right U Y W a b m)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ a m) hw) (matEq_symm (matMul_sub_left U V Y a b m)))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ image) left)

theorem equalizer_orthogonal (K r : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V a b) H b b)
    (hw : Γ ⊢[PRAAx] matEq (matMul U W a b m) (matMul V Y a b m) a m)
    (hk : Γ ⊢[PRAAx] matEq (matMul U K a b r) (matMul V K a b r) a r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose K b r) H r b b) (matSub Y W b m) r b m)
      (zeroMat r m) r m := by
  have adj := matMul_congr_left G r a a (transpose_congr_matEq hk)
  have move := matEq_trans (matMul_congr_left (matMul U W a b m) r a m adj) (matMul_congr_right _ r a m hw)
  have same := matEq_trans (pairing_isometry_rect G H U K W a b r m hu)
    (matEq_trans move (matEq_symm (pairing_isometry_rect G H V K Y a b r m hv)))
  exact matEq_trans (matMul_sub_right _ Y W r b m)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ r m) same) (matSub_self _ _ _))

#print axioms difference_left_inverse
#print axioms equalizer_orthogonal

end LeanProofs.IPRA.Analysis.RationalMetricPairing
