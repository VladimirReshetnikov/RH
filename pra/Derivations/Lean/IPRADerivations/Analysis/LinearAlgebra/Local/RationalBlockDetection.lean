import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDetectingBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # Recovering precision from one block of a field matrix

Take a right inverse of a fixed block of P. A bound for
(I ⊗ D) p^e P at e+(e+k) digits gives k digits for D
when p^e clears the inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockSchur (blk)
open RationalBlockTriangular (zeroMat)
open RationalDetectingBlock (invBlock detects)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (blockMetric blk_mul_blockMetric_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m r h V B D P i j E u : PTm n}

theorem recover_block_factor (hp : Γ ⊢[PRAAx] prime p)
    (iv : Γ ⊢[PRAAx] cleared p e V h h)
    (inv : Γ ⊢[PRAAx] matEq (matMul B V h h h) (identityMat h) h h)
    (small : Γ ⊢[PRAAx] bound p (matMul D B r h h) r h (ZT.ofNat (e+k))) :
    Γ ⊢[PRAAx] bound p D r h (ZT.ofNat k) := by
  unfold cleared at iv
  refine cancel_power_bound (e := e) hp (of_equal hp ?_ (integral_right hp small iv))
  ipra_mat_expr [inv]

theorem recover_tensor_factor (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (iv : Γ ⊢[PRAAx] cleared p e (invBlock P m h) h h)
    (small : let b := m*h
      Γ ⊢[PRAAx] bound p (matMul (blockMetric D m h)
        (scaleMat (natCode (pw p e)) P b b) b b b) b b (ZT.ofNat (e+(e+k)))) :
    Γ ⊢[PRAAx] bound p D h h (ZT.ofNat k) := by
  ipra_obtain ⟨hi,hj,inv⟩ := detects field mem live
  have prod := cancel_power_bound hp (of_equal hp
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) small)
  exact recover_block_factor hp iv inv (of_equal hp
    (matEq_symm (blk_mul_blockMetric_left D P _ _ h _ _ hi hj)) (block_bound hp prod hi hj))

#print axioms recover_block_factor
#print axioms recover_tensor_factor

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
