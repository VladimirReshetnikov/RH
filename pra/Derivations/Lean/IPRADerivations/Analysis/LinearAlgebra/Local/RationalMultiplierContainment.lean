import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealMapFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRatio
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerQuotient

/-! # Divisibility from containment of two multiples of a full ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalAlgebraQuotient (view scalar)
open RationalIntegralBlocks (integerRect integer_regular integer_mul)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

/-- Every element of T R belongs to H R. -/
def MultiplierContainment (M : PRAModel) (x : M.V) (E d R T H : PTm 1) : Prop :=
  ∀ {Z}, InIdeal M x R d Z → ∃ Y, InIdeal M x R d Y ∧
    matEq (algMul E d T Z) (algMul E d H Y) d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {R T H : PTm 1}

theorem OrderProgram.Maximal.multiplier_factor (maximal : p.Maximal M x)
    (a : fullIdeal p.E R p.d ∈ theory M x)
    (it : integerRect T p.d one ∈ theory M x) (ih : integerRect H p.d one ∈ theory M x)
    (lh : neg (vecZero H p.d) ∈ theory M x)
    (inc : MultiplierContainment M x p.E p.d R T H) :
    ∃ v, integerRect v p.d one ∈ theory M x ∧
      matEq (algMul p.E p.d H v) T p.d one ∈ theory M x := by
  let N := ratioNumerator p.E p.e p.d T H
  let b := norm p.E p.d H
  have ord := maximal.data
  have hb := ipra_fact [ord,lh] => norm_nonzero ord.andE₁ lh
  obtain ⟨iN,clear⟩ := mem_and_iff.mp (ipra_fact [ord,it,ih,hb] => ratio_clear ord it ih hb)
  have ir := ipra_fact [ord,iN] => integer_regular ord.andE₂.andE₁ iN
  have map : MapsIdeal M x R (scaleMat (natCode b) R p.d p.d) p.d (regRep p.E p.d N) := by
    intro Z z
    obtain ⟨Y,y,eq⟩ := inc z
    refine (scaled_image_iff ord a hb).mpr
      ⟨ipra_fact [ir,iz := z.integral] => integer_mul ir iz,Y,y,?_⟩
    ipra_derive [ord,hb,clear,eq]
    have c := ord.andE₁.andE₁
    apply cancel_left hb
    change _ ⊢[PRAAx] matEq (algMul p.E p.d H (algMul p.E p.d N Z))
      (algMul p.E p.d H (scaleMat (natCode b) Y p.d one)) p.d one
    ipra_alg_expr c with [clear,eq]
    linear_combination view c Z * clear + scalar c (natCode b) * eq
  have dst := ipra_fact [ord,a,hb] => dilation_full ord a hb
  obtain ⟨iw,factor⟩ := MapsIdeal.factor map ord a dst ir
  obtain ⟨iv,quot⟩ := maximal.stabilizer_quotient a iN hb iw factor
  refine ⟨_,iv,?_⟩
  ipra_derive [ord,hb,clear,quot]
  apply cancel_scale hb
  exact ipra_chain matEq_trans [
    matEq_symm (RationalMatrixScaling.scaleMat_mul_left _ _ _ _ _ _),
    RationalMatrixAlgebra.matMul_congr_right _ p.d p.d one (matEq_symm quot),clear]

#print axioms OrderProgram.Maximal.multiplier_factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
