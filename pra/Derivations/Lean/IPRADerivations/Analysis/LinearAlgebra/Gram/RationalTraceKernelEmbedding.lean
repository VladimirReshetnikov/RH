import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Recover the positive inclusion in the full lattice chart -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right matMul_hcat_vcat
  matAdd_zero_right matAdd_congr_matEq)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat_mul_right scaleMat_eq_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k h r d g t u N : PTm n}

private theorem insert_zero (N : PTm n) (pos : Γ ⊢[PRAAx] p ≐ k+h)
    (size : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let E := insertPositive N k h (r+r)
    Γ ⊢[PRAAx] matEq (matMul (negativeProjection N k p h r) E h d p) (zeroMat h p) h p ⋏
      matEq (matMul (retain k h (r+r)) E p d p) (identityMat p) p p := by
  intro E
  unfold negativeProjection
  ipra_rw [size,pos,add_assoc k h h] using [subst_matEq,subst_matMul,subst_hcatMat,
    subst_zeroMat,subst_identityMat]
  refine .andI ?_ (retain_insert N k h (r+r))
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ h (k+(h+h)) (r+r) (k+h))
    (matEq_trans (matAdd_congr_matEq (last_middle_zero N k h) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ _ _))

theorem insert_chart (P : PTm n) (rank : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) :
    let z := coordinates P N g t h
    let k := monus g one*h
    let p := g*h
    let d := u*h
    let b := (g+one)*h
    let E := insertPositive N k h (t*h+t*h)
    let W := retain k h (t*h+t*h)
    Γ ⊢[PRAAx] integerRect E d p ⋏ matEq (matMul W E p d p) (identityMat p) p p ⋏
      matEq (matMul z.negPart E h d p) (zeroMat h p) h p ⋏
      matEq (matMul (vcatMat z.pos z.negPart p h d) E b d p) (includePositive P k h) b p := by
  intro z k p d b E W
  have eq : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] p ≐ k+h := (congrMul eq (.eqRefl h)).eqTrans (by unfold k; ipra_ring)
  have size : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h) := by unfold d; ipra_rw [dim]; ipra_ring
  have cols := insert_zero N pos size
  have scaled := scaled_projection P rank size hn
  have zero := matEq_trans (matEq_symm (scaleMat_mul_right (Γ := Γ) (natCode N) z.negPart E h d p))
    (matEq_trans (matMul_congr_left E h d p scaled) cols.andE₁)
  have vanish := cancel_scale hn (matEq_trans zero (matEq_symm (matEq_trans
    (scaleMat_eq_mul_left _ _ h p) (matMul_zero_right _ _ _ _))))
  have factor := retain_on_kernel (P := P) (N := N) rank size vanish
  exact .andI (insert_dimensions N rank dim) (.andI cols.andE₂ (.andI vanish
    (matEq_trans factor.andE₂ (matEq_trans (matMul_congr_right _ b p p cols.andE₂)
      (matMul_id_right _ b p)))))

#print axioms insert_chart

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
