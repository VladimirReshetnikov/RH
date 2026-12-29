import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorMixedTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedDeterminant

/-! # Comparing cuts with a fixed right factor

The mixed tests supply the power traces for both masked determinants.
The relation TS = I + ce recovers the constant trace and converts the
product of the determinants to a comparison on the image of e.
P and Q need not annihilate one another. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (commutes subst_commutes commute_of_shift commute_mul flip
  trace_eq_of_masked_products shift_inverse)
open RationalDivision (positive subst_positive positive_nonzero rationalEq_of_eq)
open RationalIndependentColumns (idempotent subst_idempotent product_idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalMetricTraceInequalities (selfAdjoint subst_selfAdjoint)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c P Q X m N : PTm n}

def cutSystem (G A T S e c m : PTm n) :=
  symmetric G m ⋏ positivePivots G m ⋏ selfAdjoint G A m ⋏
  commutes T A m ⋏ commutes S A m ⋏ positive c ⋏ idempotent e m ⋏
  matEq (matMul T S m m m) (matAdd (identityMat m) (scaleMat c e m m) m m) m m

def cutMark (A T S P m : PTm n) :=
  idempotent P m ⋏ commutes P A m ⋏ commutes P T m ⋏ commutes P S m

ipra_subst cutSystem [subst_symmetric,subst_positivePivots,subst_selfAdjoint,subst_commutes,
  subst_positive,subst_idempotent,subst_matEq,subst_matMul,subst_matAdd,subst_identityMat,subst_scaleMat]
ipra_subst cutMark [subst_idempotent,subst_commutes]

theorem cutMark_image (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S P m) :
    Γ ⊢[PRAAx] idempotent (matMul e P m m m) m ⋏ commutes (matMul e P m m m) A m := by
  ipra_obtain ⟨_,_,_,ta,sa,hc,he,ts⟩ := h
  ipra_obtain ⟨hp,pa,pt,ps⟩ := p
  have nz := positive_nonzero hc
  have ea := commute_of_shift nz (commute_mul (flip ta) (flip sa)) ts
  exact .andI (product_idempotent he hp (commute_of_shift nz (commute_mul pt ps) ts))
    (flip (commute_mul (flip ea) (flip pa)))

theorem compare_cutTrace (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S P m) (q : Γ ⊢[PRAAx] cutMark A T S Q m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A T P Q m N (m*m))
    (s : Γ ⊢[PRAAx] mixedTests A S P Q m N (m*m))
    (x : Γ ⊢[PRAAx] idempotent X m ⋏ commutes X A m) :
    Γ ⊢[PRAAx] cutTrace G A (matMul e P m m m) X m ≐ cutTrace G A (matMul e Q m m m) X m := by
  ipra_obtain ⟨gs,gp,ha,ta,sa,hc,he,ts⟩ := h
  ipra_obtain ⟨hp,pa,pt,ps⟩ := p
  ipra_obtain ⟨hq,qa,qt,qs⟩ := q
  have constant := cutTrace_eq G X (mixedTests_constant (shift_inverse hc he ts) t) b
  have lift := left_shift ts
  have proj := left_idempotent he
  have eq := trace_eq_of_masked_products hc proj proj
    (cutPair_idempotent gs gp ha hp x.andE₁ pa x.andE₂)
    (cutPair_idempotent gs gp ha hq x.andE₁ qa x.andE₂)
    (cutPair_commutes G X ta pt) (cutPair_commutes G X ta qt)
    (cutPair_commutes G X sa ps) (cutPair_commutes G X sa qs)
    lift lift (rationalEq_of_eq constant) (cutPair_traces G X t b) (cutPair_traces G X s b)
  have reduce (Z : PTm n) := matTrace_congr_matEq (Γ := Γ) (left_mul_cutPair e G A Z X m)
  exact (reduce P).eqSymm.eqTrans (eq.eqTrans (reduce Q))

#print axioms cutMark_image
#print axioms compare_cutTrace

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
