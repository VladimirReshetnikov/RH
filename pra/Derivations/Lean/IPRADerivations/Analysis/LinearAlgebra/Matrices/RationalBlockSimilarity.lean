import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Translated powers on a quotient over a commutative rational algebra

A rectangular block map intertwining two actions still intertwines them
after adding the same regular scalar to each diagonal block. If the map
has a right inverse over the rationals, every vanishing power of the
source action vanishes on the quotient with the same exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (reg_commute)
open RationalBlockTriangular (matAdd_congr_matEq zeroMat matMul_zero_left matMul_zero_right)
open RationalCyclicAction (power power_intertwine)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h Z m d K X A Y j : PTm n}

theorem nilpotent_quotient
    (act : Γ ⊢[PRAAx] matEq (matMul K X m m d) (matMul X A m d d) m d)
    (sec : Γ ⊢[PRAAx] matEq (matMul X Y m d m) (identityMat m) m m)
    (nil : Γ ⊢[PRAAx] matEq (power A d j) (zeroMat d d) d d) :
    Γ ⊢[PRAAx] matEq (power K m j) (zeroMat m m) m m := by
  have vanish := matEq_trans (power_intertwine j act)
    (matEq_trans (matMul_congr_right X m d d nil) (matMul_zero_right m d d X))
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_inverse_pair_right (power K m j) m sec),
    matMul_congr_left Y m d m vanish, matMul_zero_left m d m Y]

theorem blockTranslate_intertwine (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z) (hx : Γ ⊢[PRAAx] isBlockAlgMat E u m d h X)
    (act : Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (d*h))
      (matMul X A (m*h) (d*h) (d*h)) (m*h) (d*h)) :
    Γ ⊢[PRAAx] matEq (matMul (blockTranslate K Z m h) X (m*h) (m*h) (d*h))
      (matMul X (blockTranslate A Z d h) (m*h) (d*h) (d*h)) (m*h) (d*h) :=
  ipra_chain matEq_trans [
    matMul_add_left K (blockShift Z m h) X (m*h) (m*h) (d*h),
    matAdd_congr_matEq act (reg_commute alg hz hx),
    matEq_symm (matMul_add_right X A (blockShift Z d h) (m*h) (d*h) (d*h))]

theorem blockTranslate_nilpotent (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z) (hx : Γ ⊢[PRAAx] isBlockAlgMat E u m d h X)
    (act : Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (d*h))
      (matMul X A (m*h) (d*h) (d*h)) (m*h) (d*h))
    (sec : Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (d*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (nil : Γ ⊢[PRAAx] matEq (power (blockTranslate A Z d h) (d*h) j)
      (zeroMat (d*h) (d*h)) (d*h) (d*h)) :
    Γ ⊢[PRAAx] matEq (power (blockTranslate K Z m h) (m*h) j)
      (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  nilpotent_quotient (blockTranslate_intertwine alg hz hx act) sec nil

#print axioms nilpotent_quotient
#print axioms blockTranslate_intertwine
#print axioms blockTranslate_nilpotent

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
