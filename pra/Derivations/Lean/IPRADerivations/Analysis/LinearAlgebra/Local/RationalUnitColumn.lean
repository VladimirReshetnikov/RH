import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalZeroNorm

/-! # Products and inverses of integral columns of norm one -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

structure UnitColumn (M : PRAModel) (x : M.V) (p : OrderProgram) (v : PTm 1) : Prop where
  integral : integerRect v p.d one ∈ theory M x
  unit : (norm p.E p.d v ≐ one) ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S v w : PTm 1}

theorem FixedUnit.column (h : FixedUnit M x p S v) : UnitColumn M x p v :=
  ⟨h.integral,h.unit⟩

theorem UnitColumn.mul (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    UnitColumn M x p (algMul p.E p.d v w) := by
  constructor
  · ipra_derive [ord,iv := a.integral,iw := b.integral]
    exact integer_product ord.andE₂.andE₁ iv iw
  · ipra_derive [ord,iv := a.integral,iw := b.integral,hv := a.unit,hw := b.unit]
    exact ipra_chain [← norm_product ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ iv iw,
      congrMul hv hw,one_mul one]

theorem UnitColumn.inverse (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    UnitColumn M x p (unitInverse p.E p.e p.d v) ∧
      matEq (algMul p.E p.d v (unitInverse p.E p.e p.d v)) p.e p.d one ∈ theory M x := by
  have pair := ipra_fact [ord,iv := a.integral,hv := a.unit] =>
    inverse_of_norm ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iv hv
  obtain ⟨iw,eq⟩ := mem_and_iff.mp (mem_and_iff.mp pair).2
  refine ⟨⟨iw,?_⟩,eq⟩
  ipra_derive [ord,pair]
  exact norm_of_inverse ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁
    (inverse_symm ord.andE₁.andE₁ pair)

theorem UnitColumn.live (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    neg (vecZero v p.d) ∈ theory M x := by
  ipra_derive [ord,iv := a.integral,hv := a.unit]
  have pos := le_congr (.eqRefl one) hv.eqSymm (le_refl one)
  exact .impI ((OrderTactics.ne_zero_of_one_le pos).wk.impE
    (norm_of_zero ord.andE₂.andE₁.wk iv.wk ord.andE₂.andE₂.andE₂.andE₂.wk Prf.hyp0))

#print axioms FixedUnit.column
#print axioms UnitColumn.mul
#print axioms UnitColumn.inverse
#print axioms UnitColumn.live

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
