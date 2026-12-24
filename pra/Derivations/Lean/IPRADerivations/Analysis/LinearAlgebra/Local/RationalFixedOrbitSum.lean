import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # The orbit sum on fixed columns

Every power fixes the same rectangular input, so the n-term sum acts by n. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one)
open RationalNaturalScaling (scale_zero scale_succ)
open RationalSignedInteger (natCode subst_natCode)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem power_fixed (n : PTm k) {S d X m : PTm k}
    (fix : Γ ⊢[PRAAx] matEq (matMul S X d d m) X d m) :
    Γ ⊢[PRAAx] matEq (matMul (power S d n) X d d m) X d m := by
  ipra_binduct n using [subst_matEq,subst_matMul,subst_power]
  · ipra_rw [power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_left _ _ _
  · ipra_step [ih] with [fix] using [subst_matEq,subst_matMul,subst_power]
    ipra_rw [power_succ] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ ih) fix)

theorem scaledOrbit_fixed (n : PTm k) {S d X m : PTm k}
    (fix : Γ ⊢[PRAAx] matEq (matMul S X d d m) X d m) :
    Γ ⊢[PRAAx] matEq (matMul (scaledOrbit S d one n) X d d m)
      (scaleMat (natCode n) X d m) d m := by
  ipra_binduct n using [subst_matEq,subst_matMul,subst_scaledOrbit,subst_scaleMat,subst_natCode]
  · ipra_rw [scaledOrbit_zero] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (scale_zero _ _ _))
  · ipra_step [ih] with [fix] using [subst_matEq,subst_matMul,subst_scaledOrbit,
      subst_scaleMat,subst_natCode]
    ipra_scope i _ _ shifting [S,d,X,m]
    refine matEq_trans (matMul_congr_left X' d' d' m' (matEq_of_eq (scaledOrbit_succ S' d' one i))) ?_
    exact ipra_chain matEq_trans [
      matMul_add_left _ _ _ _ _ _,
      matAdd_congr_matEq
        (matEq_trans (matMul_congr_left X' d' d' m' (scaleMat_one _ _ _)) ih)
        (power_fixed i fix),
      scale_succ i X' d' m']

#print axioms power_fixed
#print axioms scaledOrbit_fixed

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
