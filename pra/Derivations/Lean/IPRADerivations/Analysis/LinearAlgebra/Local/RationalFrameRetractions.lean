import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCrossTraces
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScalePrecision

/-! # A pair of integral maps for a scaled local frame

The forward scale fixes the first summand. The cleared inverse
fixes the complementary summand. The two maps therefore recover
the identity on either side of the change of frame, even after
reduction modulo a prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalModuleLength (pInvPow subst_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right subst_scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e i A m b r B C D U k X Y : PTm n}

def returnScale (p a B C D U m b r : PTm n) :=
  clearPower p a (frameScale (pInvPow p a) B C D U m b r) m

ipra_subst returnScale [clearPower,subst_scaleMat,subst_frameScale,subst_pInvPow,subst_natCode,subst_ap2]

theorem returnScale_actions (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let R := returnScale p a B C D U m b r
    Γ ⊢[PRAAx] matEq (matMul R D m m r) D m r ⋏ matEq (matMul U R r m m) U r m := by
  ipra_obtain ⟨_,qd,_,uq⟩ := frameScale_actions (pInvPow p a) x
  refine .andI ?_ ?_
  · exact ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
      scaleMat_congr_matEq (rationalEq_refl _) qd,clear_power_inverse a D m r hp]
  · exact ipra_chain matEq_trans [scaleMat_mul_left _ _ _ _ _ _,
      scaleMat_congr_matEq (rationalEq_refl _) uq,clear_power_inverse a U r m hp]

theorem frameScale_retractions (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let P := frameScale (natCode (pw p a)) B C D U m b r
    let R := returnScale p a B C D U m b r
    let F := matMul B C m b m
    let G := matMul D U m r m
    Γ ⊢[PRAAx] matEq (matAdd (matMul F P m m m) (matMul R G m m m) m m) (identityMat m) m m ⋏
      matEq (matAdd (matMul P F m m m) (matMul G R m m m) m m) (identityMat m) m m := by
  ipra_obtain ⟨pb,_,cp,_⟩ := frameScale_actions (natCode (pw p a)) x
  ipra_obtain ⟨rd,ur⟩ := returnScale_actions a hp x
  unfold plane at x
  ipra_obtain ⟨_,_,_,_,_,_,_,_,part,_⟩ := x
  dsimp only
  refine .andI (matEq_trans (matAdd_congr_matEq ?_ ?_) part)
    (matEq_trans (matAdd_congr_matEq ?_ ?_) part)
  · ipra_mat_mul [cp]
  · ipra_mat_mul [rd]
  · ipra_mat_mul [pb]
  · ipra_mat_mul [ur]

theorem frameScale_signature (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (go : let P := frameScale (natCode (pw p a)) B C D U m b r
      Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m)
    (back : let R := returnScale p a B C D U m b r
      Γ ⊢[PRAAx] modAt p k (matMul X R m m m) (matMul R Y m m m) m m) :
    Γ ⊢[PRAAx] traceSignature p k m N X ≐ traceSignature p k m N Y := by
  have ids := frameScale_retractions a hp x
  unfold plane at x
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := x
  exact signature_of_opposite_maps N hp ix iy (integralRect_matMul _ _ _ _ _ _ hp ib ic)
    (integralRect_matMul _ _ _ _ _ _ hp id iu) ids.andE₁ ids.andE₂ go back

#print axioms returnScale_actions
#print axioms frameScale_retractions
#print axioms frameScale_signature

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
