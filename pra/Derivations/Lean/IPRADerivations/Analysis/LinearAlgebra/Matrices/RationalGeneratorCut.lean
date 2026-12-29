import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTestCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftProjector

/-! # A fixed generator at the cut level

Only the forward and backward operators must commute with K.
The mark commutes with the forward operator and K. The adjoint
identities give the remaining commutations for each power test. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (commutes subst_commutes flip commute_mul commute_of_shift)
open RationalDivision (positive subst_positive positive_nonzero)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMetricTraceInequalities
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K T S e c δ X m : PTm n}

def generatorCut (G K T S e c δ m : PTm n) :=
  symmetric G m ⋏ positivePivots G m ⋏ scaledAdjoint G T S δ m ⋏ nonzero δ ⋏
  commutes T K m ⋏ commutes S K m ⋏ positive c ⋏ idempotent e m ⋏
  matEq (matMul T S m m m) (matAdd (identityMat m) (scaleMat c e m m) m m) m m

def generatorMark (G K T X m : PTm n) :=
  orthProjector G X m ⋏ commutes X K m ⋏ commutes X T m

ipra_subst generatorCut [subst_symmetric,subst_positivePivots,subst_scaledAdjoint,subst_nonzero,
  subst_commutes,subst_positive,subst_idempotent,subst_matEq,subst_matMul,subst_matAdd,
  subst_identityMat,subst_scaleMat]
ipra_subst generatorMark [subst_orthProjector,subst_commutes]

theorem generatorCut_at (i : PTm n)
    (h : Γ ⊢[PRAAx] generatorCut G K T S e c δ m)
    (p : Γ ⊢[PRAAx] generatorMark G K T X m) :
    Γ ⊢[PRAAx] cutSystem G (powerTest G K m i) T S e c m ⋏ cutMark (powerTest G K m i) T S X m := by
  ipra_obtain ⟨gs,gp,adj,nz,tk,sk,hc,he,ts⟩ := h
  ipra_obtain ⟨pr,xk,xt⟩ := p
  exact .andI (cutSystem_of_adjoint gs gp (selfAdjoint_adjointSum _ gs gp)
    (commutes_powerTest i gs gp nz adj tk sk) adj hc he ts)
    (cutMark_of_adjoint gs gp pr.andE₁ pr.andE₂
      (commutes_powerTest_self i gs gp pr.andE₂ xk) xt adj)

theorem generatorCut_mean
    (h : Γ ⊢[PRAAx] generatorCut G K T S e c δ m)
    (p : Γ ⊢[PRAAx] generatorMark G K T X m) :
    Γ ⊢[PRAAx] commutes K e m ⋏ commutes X e m ⋏ orthProjector G (matMul e X m m m) m := by
  ipra_obtain ⟨gs,gp,adj,_,tk,sk,hc,he,ts⟩ := h
  ipra_obtain ⟨pr,_,xt⟩ := p
  have nz := positive_nonzero hc
  have xs := commutes_scaledAdjoint gs gp pr.andE₂ adj xt
  have ex := commute_of_shift nz (commute_mul xt xs) ts
  have pe := orthProjector_of_shift gs gp adj hc he ts
  exact .andI (flip (commute_of_shift nz (commute_mul (flip tk) (flip sk)) ts))
    (.andI (flip ex) (orthProjector_product pe pr ex))

#print axioms generatorCut_at
#print axioms generatorCut_mean

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
