import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeNormSplit

/-! # An element norm from scaled product identities -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalImageTransport (integer_scale)
open RationalMatrixAlgebra (matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixValuation (nat_scale_congr)
open RationalStarAlgebraTraceForm (algCoords_regRep)

/-- An element map between orders. The scaled product identity includes
multiplicativity at m = 1. No additive property of the map is needed. -/
structure RelativeNorm (M : PRAModel) (x : M.V) (p q : OrderProgram) (ν : PTm 2) (n : PTm 1) : Prop where
  source : orderData p.E p.e p.d p.D ∈ theory M x
  target : orderData q.E q.e q.d q.D ∈ theory M x
  integral : ∀ {X}, integerRect X p.d one ∈ theory M x → integerRect (inst2 ν X (var 0)) q.d one ∈ theory M x
  unit : matEq (inst2 ν p.e (var 0)) q.e q.d one ∈ theory M x
  absolute : ∀ {X}, integerRect X p.d one ∈ theory M x →
    (norm q.E q.d (inst2 ν X (var 0)) ≐ norm p.E p.d X) ∈ theory M x
  link : ∀ {X Y Z m}, le one m ∈ theory M x → integerRect X p.d one ∈ theory M x →
    integerRect Y p.d one ∈ theory M x → integerRect Z p.d one ∈ theory M x →
    matEq (algMul p.E p.d X Y) (scaleMat (natCode m) Z p.d one) p.d one ∈ theory M x →
    matEq (algMul q.E q.d (inst2 ν X (var 0)) (inst2 ν Y (var 0)))
      (scaleMat (natCode (pw m n)) (inst2 ν Z (var 0)) q.d one) q.d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {X Y m : PTm 1}

theorem RelativeNorm.mul (h : RelativeNorm M x p q ν n)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x) :
    matEq (algMul q.E q.d (inst2 ν X (var 0)) (inst2 ν Y (var 0)))
      (inst2 ν (algMul p.E p.d X Y) (var 0)) q.d one ∈ theory M x := by
  have iz := ipra_fact [ord := h.source,ix,iy] => integer_product ord.andE₂.andE₁ ix iy
  have f := h.link (m := one) (by ipra_derive []; exact le_refl one) ix iy iz
    (by ipra_derive []; exact matEq_symm (scaleMat_one _ _ _))
  ipra_derive [f]
  exact ipra_chain matEq_trans [f,nat_scale_congr _ _ _ (pw_base_one n),scaleMat_one _ _ _]

theorem RelativeNorm.scale_unit (h : RelativeNorm M x p q ν n) (hm : le one m ∈ theory M x) :
    matEq (inst2 ν (scaleMat (natCode m) p.e p.d one) (var 0))
      (scaleMat (natCode (pw m n)) q.e q.d one) q.d one ∈ theory M x := by
  have ie := ipra_fact [ord := h.source] => ord.andE₂.andE₂.andE₁
  have im := ipra_fact [ie] => integer_scale m ie
  have f := h.link hm im ie ie (ipra_fact [ord := h.source] =>
    algCoords_regRep p.E p.e p.d _ ord.andE₁.andE₁.andE₁)
  ipra_derive [ord := h.target,u := h.unit,f]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [f,u]
  linear_combination f + (RationalAlgebraQuotient.scalar c (natCode (pw m n)) -
    RationalAlgebraQuotient.view c (inst2 ν (scaleMat (natCode m) p.e p.d one) (var 0))) * u

#print axioms RelativeNorm.mul
#print axioms RelativeNorm.scale_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
