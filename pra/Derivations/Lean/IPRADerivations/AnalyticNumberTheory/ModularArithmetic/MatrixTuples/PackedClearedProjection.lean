import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledProjectedTraces
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledQuotient

/-! # Reading a quotient of a rational action at one prime

The source is an arbitrary rational matrix X. The clearing exponent
b is computed from X. Only its cleared multiple p^b X is packed.
A projection may have a right inverse up to p^l. At precision
1 + l + bk, this still carries a zero kth power down to the residue
field, even if X is nonintegral in the given basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 24700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalCyclicAction (power power_scaleMat)
open RationalLocalInversion (clearMatExp subst_clearMatExp clearMat subst_clearMat
  clearMatScale integralRect_clearMat)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_right)
open RationalMatrixScaling (scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X t m r Y H J l k : PTm n}

def readPrecision (p X t k l : PTm n) := quotientPrecision (clearMatExp p X t t) k l

def clearedProjection (p X t k l r Y m H J : PTm n) :=
  let a := readPrecision p X t k l
  let q := pw p a
  let D := pw p (clearMatExp p X t t)
  let Z := localPack p a t t (clearMat p X t t)
  lt H (size q m t) ⋏ mul q m t m H J ≐ scalarMatrix q m (pw p l) ⋏
  mul q m m t (mul q m m m (scalarMatrix q m D) Y) H ≐
    mul q m t t H (mul q t t t (scalarMatrix q t r) Z)

ipra_subst readPrecision [subst_quotientPrecision,subst_clearMatExp]
ipra_subst clearedProjection [subst_readPrecision,subst_clearMatExp,subst_clearMat,subst_localPack,
  subst_mul,subst_size,subst_scalarMatrix,subst_ap2]

theorem readPrecision_pos (p X t k l : PTm n) :
    Γ ⊢[PRAAx] le one (readPrecision p X t k l) := Common.one_le_succ _

theorem cleared_nilpotent (p : PTm n)
    (nil : Γ ⊢[PRAAx] matEq (power X t k) (zeroMat t t) t t) :
    Γ ⊢[PRAAx] matEq (power (clearMat p X t t) t k) (zeroMat t t) t t :=
  ipra_chain matEq_trans [power_scaleMat (clearMatScale p X t t) X t k,
    scaleMat_eq_mul_left _ _ _ _,matMul_congr_right _ _ _ _ nil,matMul_zero_right _ _ _ _]

theorem clearedProjection_nilpotent (hp : Γ ⊢[PRAAx] prime p)
    (proj : Γ ⊢[PRAAx] clearedProjection p X t k l r Y m H J)
    (nil : Γ ⊢[PRAAx] matEq (power X t k) (zeroMat t t) t t) :
    Γ ⊢[PRAAx] matrixPower p m (changeBase (pw p (readPrecision p X t k l)) p m m Y) k ≐ zero := by
  have pos := readPrecision_pos (Γ := Γ) p X t k l
  have kill := localPack_nilpotent hp pos (integralRect_clearMat _ _ _ _ hp) (cleared_nilpotent p nil)
  exact reduce_scaled_quotient (b := clearMatExp p X t t) (l := l) hp proj.andE₁
    proj.andE₂.andE₁ proj.andE₂.andE₂ (matrixPower_scale_zero r (le_trans hp.andE₁ (le_base_pw pos)) kill)

#print axioms readPrecision_pos
#print axioms cleared_nilpotent
#print axioms clearedProjection_nilpotent

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
