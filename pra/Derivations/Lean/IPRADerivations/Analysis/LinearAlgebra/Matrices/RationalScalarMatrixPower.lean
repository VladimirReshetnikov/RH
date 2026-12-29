import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicPencil
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction

/-! # Powers after cancelling a rational characteristic pencil

Adding the original matrix to its pencil gives the scalar matrix tI.
Every power therefore has scalar t raised to the same exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixScaling

open_ipra
open RationalBlockTriangular (matAdd)
open RationalCharacteristicVariation (pencilAt)
open RationalCyclicAction (power subst_power power_zero power_succ power_of_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalScalarPowerGaussianEmbedding renaming power → spower, subst_power → subst_spower,
  power_zero → spower_zero, power_succ → spower_succ

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_scalarMat (a m k : PTm n) :
    Γ ⊢[PRAAx] matEq (power (scalarMat a m) m k) (scalarMat (spower a k) m) m m := by
  refine matEq_trans ?_ (matEq_trans (scaleMat_eq_mul_left (spower a k) (identityMat m) m m)
    (matMul_id_right _ _ _))
  ipra_binduct k using [subst_matEq,subst_power,subst_scalarMat,subst_scaleMat,subst_spower,
    subst_identityMat]
  · ipra_rw [power_zero,spower_zero] using [subst_matEq,subst_scaleMat]
    exact matEq_symm (scaleMat_one _ _ _)
  · ipra_step [ih] using [subst_matEq,subst_power,subst_scalarMat,subst_scaleMat,subst_spower,
      subst_identityMat]
    ipra_rw [power_succ,spower_succ] using [subst_matEq,subst_scaleMat]
    exact ipra_chain matEq_trans [matMul_congr_right _ _ _ _ ih,
      matEq_symm (scaleMat_eq_mul_left _ _ _ _), scaleMat_comm _ _ _ _ _,
      scaleMat_scaleMat _ _ _ _ _]

theorem pencilAt_cancel (Z h t : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (pencilAt Z h t) Z h h) (scalarMat t h) h h :=
  matAdd_sub_cancel (scalarMat t h) Z h h

theorem pencilAt_shift_power (Z h t k : PTm n) :
    Γ ⊢[PRAAx] matEq (power (matAdd (pencilAt Z h t) Z h h) h k)
      (scalarMat (spower t k) h) h h :=
  matEq_trans (power_of_matEq k (pencilAt_cancel Z h t)) (power_scalarMat t h k)

#print axioms power_scalarMat
#print axioms pencilAt_cancel
#print axioms pencilAt_shift_power

end LeanProofs.IPRA.Analysis.RationalMatrixScaling
