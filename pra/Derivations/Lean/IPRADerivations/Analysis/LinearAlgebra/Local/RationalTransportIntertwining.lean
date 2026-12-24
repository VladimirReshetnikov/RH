import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChainScale

/-! # Transporting a rectangular intertwiner across two scaled bases

The source denominator acts on the right. The target denominator
cancels against the same factor in the numerator of the new map.
Only the target basis must be invertible. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h d E E' D D' H G W P X a b c : PTm n}

private theorem source_action {T U V M s : PTm n}
    (eq : Γ ⊢[PRAAx] matEq M (scaleMat (natCode s) (matMul P H d h h) d h) d h)
    (src : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode a) H h h) U h h h)
      (matMul V H h h h) h h)
    (old : Γ ⊢[PRAAx] matEq (matMul T P d d h) (matMul P V d h h) d h) :
    Γ ⊢[PRAAx] matEq (matMul T M d d h) (matMul M (scaleMat (natCode a) U h h) d h h) d h := by
  let A := scaleMat (natCode a) U h h
  have move := ipra_chain matEq_trans [matEq_symm src,scaleMat_mul_right (natCode a) H U h h h,
    matEq_symm (scaleMat_mul_left (natCode a) H U h h h)]
  have step := ipra_chain matEq_trans [
    matEq_symm (matMul_assoc T P H d d h h),matMul_congr_left H d h h old,
    matMul_assoc P V H d h h h,matMul_congr_right P d h h move,
    matEq_symm (matMul_assoc P H A d h h h)]
  exact ipra_chain matEq_trans [matMul_congr_right T d d h eq,
    scaleMat_mul_left (natCode s) T (matMul P H d h h) d d h,
    scaleMat_congr_matEq (rationalEq_refl (natCode s)) step,
    matEq_symm (scaleMat_mul_right (natCode s) (matMul P H d h h) A d h h),
    matMul_congr_left A d h h (matEq_symm eq)]

private theorem target_action {T : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (gw : Γ ⊢[PRAAx] matEq (matMul G W d d h)
      (scaleMat (natCode (c*b)) (matMul P H d h h) d h) d h)
    (dst : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode c) G d d) T d d d)
      (multiplied D G d (matMul G (matMul W X d h one) d d one)) d d) :
    Γ ⊢[PRAAx] matEq (matMul G T d d d)
      (scaleMat (natCode b) (multiplied D G d (matMul P (matMul H X h h one) d h one)) d d) d d := by
  let Z := matMul P (matMul H X h h one) d h one
  let s := natCode (c*b)
  have arg := ipra_chain matEq_trans [matEq_symm (matMul_assoc G W X d d h one),
    matMul_congr_left X d h one gw,scaleMat_mul_right s (matMul P H d h h) X d h one,
    scaleMat_congr_matEq (rationalEq_refl s) (matMul_assoc P H X d h h one)]
  have act := matEq_trans (regRep_congr_matEq (E := D) arg) (regRep_scale s D d Z)
  apply cancel_scale hc
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode c) G T d d d),dst,
    matMul_congr_left G d d d act,scaleMat_mul_right s (regRep D d Z) G d d d,
    matEq_symm (nat_scale_mul c b (multiplied D G d Z) d d)]

theorem transport_intertwining (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one c)
    (gw : Γ ⊢[PRAAx] matEq (matMul G W d d h)
      (scaleMat (natCode (c*b)) (matMul P H d h h) d h) d h)
    (src : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode a) H h h) (regRep E' h X) h h h)
      (multiplied E H h (matMul H X h h one)) h h)
    (dst : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode c) G d d)
      (regRep D' d (matMul W X d h one)) d d d)
      (multiplied D G d (matMul G (matMul W X d h one) d d one)) d d)
    (old : Γ ⊢[PRAAx] matEq
      (matMul (regRep D d (matMul P (matMul H X h h one) d h one)) P d d h)
      (matMul P (regRep E h (matMul H X h h one)) d h h) d h) :
    Γ ⊢[PRAAx] matEq (matMul (regRep D' d (matMul W X d h one)) W d d h)
      (scaleMat (natCode (b*a)) (matMul W (regRep E' h X) d h h) d h) d h := by
  let T := regRep D d (matMul P (matMul H X h h one) d h one)
  let U := regRep E' h X
  let V := regRep D' d (matMul W X d h one)
  have step := ipra_chain matEq_trans [matMul_assoc T G W d d d h,source_action gw src old,
    scaleMat_mul_left (natCode a) (matMul G W d d h) U d h h,
    scaleMat_congr_matEq (rationalEq_refl (natCode a)) (matMul_assoc G W U d d h h)]
  apply cancel_left pg
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc G V W d d d h),matMul_congr_left W d d h (target_action hc gw dst),
    scaleMat_mul_right (natCode b) (matMul T G d d d) W d d h,
    scaleMat_congr_matEq (rationalEq_refl (natCode b)) step,
    nat_scale_mul b a (matMul G (matMul W U d h h) d d h) d h,
    matEq_symm (scaleMat_mul_left (natCode (b*a)) G (matMul W U d h h) d d h)]

#print axioms transport_intertwining

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
