import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePairedLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectKey

/-! # Decode a common matrix reduction from the frame residue key -/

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

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMetricPairing (difference_of_common_reduction)

variable {R S Z t E : PTm n}

open RationalLatticeBox (rectKey subst_rectKey rectKey_same)

variable {decoder : PTm 2} {ctx : PTm n}

/-- Within one fixed label the residue of the frame determines a lift of
the entire reduced matrix. Each row checks only its own decoding. -/
def reducedAt (decoder : PTm 2) (ctx R Z M q t : PTm n) :=
  integerMatrix R q ⋏ matEq R (inst2 decoder (rectKey (matMul R Z q q t) q t M) ctx) q q

ipra_subst reducedAt [subst_integerMatrix,subst_matEq,subst_inst2,subst_rectKey,subst_matMul]

theorem decode_same (hm : Γ ⊢[PRAAx] le one M)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (r : Γ ⊢[PRAAx] reducedAt decoder ctx R Z M q t)
    (s : Γ ⊢[PRAAx] reducedAt decoder ctx S Z M q t)
    (a : Γ ⊢[PRAAx] integerRect A q t ⋏
      matEq (matSub (matMul S Z q q t) (matMul R Z q q t) q t) (scaleMat (natCode M) A q t) q t) :
    Γ ⊢[PRAAx] matEq R S q q := by
  have same := rectKey_same hm (integer_mul s.andE₁ z) (integer_mul r.andE₁ z) a.andE₁ a.andE₂
  have hit := s.andE₂
  ipra_rw [same] at hit using [subst_inst2,subst_matEq]
  exact matEq_trans r.andE₂ (matEq_symm hit)

theorem pair_of_frame (hm : Γ ⊢[PRAAx] le one M)
    (l : Γ ⊢[PRAAx] special W L D M q)
    (x : Γ ⊢[PRAAx] matrixLift W G R X A M q) (y : Γ ⊢[PRAAx] matrixLift W H S Y B M q)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (r : Γ ⊢[PRAAx] reducedAt decoder ctx R Z M q t)
    (s : Γ ⊢[PRAAx] reducedAt decoder ctx S Z M q t)
    (fix : Γ ⊢[PRAAx] matEq (matMul E Z q q t) Z q t)
    (fac : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) E q q q) Y q q) :
    Γ ⊢[PRAAx] liftedPair W G H X Y (matSub B A q q) M q :=
  pair_of_reductions x y (decode_same hm z r s (frame_quotient l x y z fix fac))

#print axioms pair_of_frame

end LeanProofs.IPRA.Analysis.RationalSplitColumn
