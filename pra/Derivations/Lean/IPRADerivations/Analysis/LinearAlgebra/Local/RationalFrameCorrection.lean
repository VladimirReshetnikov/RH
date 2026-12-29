import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCorrectionPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameIntertwining

/-! # Exact conjugacy after simultaneous correction in a scaled frame

We change both integral inputs within their residue classes. The forward
map and the cleared inverse act as complementary retractions, so this
works at every precision, even below the frame exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (modAt)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U X Y : PTm n}

def frameCorrectSource (p a B C D U m b r X Y : PTm n) :=
  correctSource (frameScale (natCode (pw p a)) B C D U m b r)
    (returnScale p a B C D U m b r) (matMul B C m b m) (matMul D U m r m) X Y m

def frameCorrectTarget (p a B C D U m b r X Y : PTm n) :=
  correctTarget (frameScale (natCode (pw p a)) B C D U m b r)
    (returnScale p a B C D U m b r) (matMul B C m b m) (matMul D U m r m) X Y m

ipra_subst [frameCorrectSource,frameCorrectTarget] [subst_correctSource,subst_correctTarget,
  subst_frameScale,subst_returnScale,subst_natCode,subst_ap2,subst_matMul]

theorem frameScale_cleared (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let s := natCode (pw p a)
    let P := frameScale s B C D U m b r
    let R := returnScale p a B C D U m b r
    Γ ⊢[PRAAx] matEq (matMul P R m m m) (scaleMat s (identityMat m) m m) m m ⋏
      matEq (matMul R P m m m) (scaleMat s (identityMat m) m m) m m := by
  ipra_obtain ⟨l,r'⟩ := frameScale_inverse a hp x
  exact .andI (matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) l))
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) r'))

theorem corrected_frame_conjugate (a X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let L := frameCorrectSource p a B C D U m b r X Y
    let K := frameCorrectTarget p a B C D U m b r X Y
    Γ ⊢[PRAAx] matEq L (inScaledFrame p a B C D U m b r K) m m := by
  ipra_obtain ⟨pr,rp⟩ := frameScale_cleared a hp x
  have h := (corrected_intertwine (matMul B C m b m) (matMul D U m r m) X Y pr rp).andE₁
  exact matEq_symm (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm h))
    (matMul_inverse_pair_left _ _ (frameScale_inverse a hp x).andE₂))

theorem corrected_frame (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (go : let P := frameScale (natCode (pw p a)) B C D U m b r
      Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m)
    (back : let R := returnScale p a B C D U m b r
      Γ ⊢[PRAAx] modAt p k (matMul X R m m m) (matMul R Y m m m) m m) :
    let L := frameCorrectSource p a B C D U m b r X Y
    let K := frameCorrectTarget p a B C D U m b r X Y
    Γ ⊢[PRAAx] integralRect p L m m ⋏ integralRect p K m m ⋏
      modAt p k L X m m ⋏ modAt p k K Y m m ⋏ matEq L (inScaledFrame p a B C D U m b r K) m m := by
  have h := x
  unfold plane at h
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := h
  have iF := integralRect_matMul _ _ _ _ _ _ hp ib ic
  have iG := integralRect_matMul _ _ _ _ _ _ hp id iu
  have j := corrected_integral hp (frameScale_integral a hp x) (frameScale_clear_integral a hp x)
    iF iG ix iy
  ipra_obtain ⟨l,r'⟩ := frameScale_retractions a hp x
  have d := corrected_precision hp iF iG l r' go back
  exact ipra_and [j.andE₁,j.andE₂,d.andE₁,d.andE₂,corrected_frame_conjugate a X Y hp x]

#print axioms frameScale_cleared
#print axioms corrected_frame_conjugate
#print axioms corrected_frame

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
