import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierContainment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm

/-! # Equal multiples of a full ideal differ by a unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalAlgebraQuotient (view)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra (matEq)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {R T H : PTm 1}

theorem OrderProgram.Maximal.multiplier_unit (maximal : p.Maximal M x)
    (a : fullIdeal p.E R p.d ∈ theory M x)
    (it : integerRect T p.d one ∈ theory M x) (lt : neg (vecZero T p.d) ∈ theory M x)
    (ih : integerRect H p.d one ∈ theory M x) (lh : neg (vecZero H p.d) ∈ theory M x)
    (inc : MultiplierContainment M x p.E p.d R T H)
    (rev : MultiplierContainment M x p.E p.d R H T) :
    ∃ v, integerRect v p.d one ∈ theory M x ∧ (norm p.E p.d v ≐ one) ∈ theory M x ∧
      matEq (algMul p.E p.d H v) T p.d one ∈ theory M x := by
  obtain ⟨v,iv,hv⟩ := maximal.multiplier_factor a it ih lh inc
  obtain ⟨w,iw,hw⟩ := maximal.multiplier_factor a ih it lt rev
  refine ⟨v,iv,?_,hv⟩
  ipra_derive [ord := maximal.data,lh,iv,iw,hv,hw]
  have c := ord.andE₁.andE₁
  refine norm_of_inverse (w := w) c.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁
    (.andI iv (.andI iw ?_))
  apply cancel_left (norm_nonzero ord.andE₁ lh)
  change _ ⊢[PRAAx] matEq (algMul p.E p.d H (algMul p.E p.d v w))
    (algMul p.E p.d H p.e) p.d one
  ipra_alg_expr c with [hv,hw]
  linear_combination view c w * hv + hw

#print axioms OrderProgram.Maximal.multiplier_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
