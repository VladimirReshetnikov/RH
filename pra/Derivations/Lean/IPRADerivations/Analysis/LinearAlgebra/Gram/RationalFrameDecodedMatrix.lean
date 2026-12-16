import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReductionTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalQuotient

/-! # Decode a matrix reduction from the image of the original columns -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

theorem restore_reduction (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerMatrix X q) (ir : Γ ⊢[PRAAx] integerMatrix R q)
    (same : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey R q q M) :
    Γ ⊢[PRAAx] matEq X
      (matAdd R (scaleMat (natCode M) (rectQuotient M X R q q) q q) q q) q q := by
  have e := (rectKey_quotient hm ix ir same).andE₂
  exact matEq_trans (matEq_symm (matAdd_sub_cancel X R q q))
    (matEq_trans (matAdd_comm _ R q q) (matAdd_congr_matEq (matEq_refl R q q) e))

theorem rectKey_mul (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerMatrix X q) (ir : Γ ⊢[PRAAx] integerMatrix R q)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (same : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey R q q M) :
    Γ ⊢[PRAAx] rectKey (matMul X Z q q t) q t M ≐ rectKey (matMul R Z q q t) q t M := by
  have e := lift_columns Z t (restore_reduction hm ix ir same)
  exact rectKey_same hm (integer_mul ix z) (integer_mul ir z)
    (integer_mul (rectKey_quotient hm ix ir same).andE₁ z)
    (matEq_symm (RationalLocalQuotient.difference_of_sum e))

def readReduction (decoder : PTm 2) (ctx X Z M q t : PTm n) :=
  inst2 decoder (rectKey (matMul X Z q q t) q t M) ctx

theorem reduced_of_read (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerMatrix X q) (ir : Γ ⊢[PRAAx] integerMatrix R q)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (same : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey R q q M)
    (e : Γ ⊢[PRAAx] R ≐ readReduction decoder ctx X Z M q t) :
    Γ ⊢[PRAAx] reducedAt decoder ctx R Z M q t := by
  have key := rectKey_mul hm ix ir z same
  unfold readReduction at e
  ipra_rw [key] at e using [subst_inst2]
  exact .andI ir (matEq_of_eq e)

#print axioms rectKey_mul
#print axioms reduced_of_read

end LeanProofs.IPRA.Analysis.RationalSplitColumn
