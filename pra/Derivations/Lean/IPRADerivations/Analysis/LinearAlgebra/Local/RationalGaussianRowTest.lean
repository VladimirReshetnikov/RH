import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianBasisBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianBasisError
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSize

/-! # Uniform bounds on units from finite tests at one place -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerRect)
open RationalRowEvaluation (evaluate defect basis_error)
open RationalStarAlgebraTraceForm (stdCol)

/-- At one place, check only the two rows, the basis images and their
pairwise multiplication errors. -/
structure GaussianRowTest (M : PRAModel) (x : M.V) (p : OrderProgram)
    (U V Q L Δ : PTm 1) : Prop where
  realRow : integerRect U one p.d ∈ theory M x
  imagRow : integerRect V one p.d ∈ theory M x
  bound : ∀ j, lt j p.d ∈ theory M x →
    le (norm1 (evaluate U V p.d (stdCol p.d j))) L ∈ theory M x
  error : ∀ j k, lt j p.d ∈ theory M x → lt k p.d ∈ theory M x →
    le (norm1 (defect p.E p.d Q U V (stdCol p.d j) (stdCol p.d k))) Δ ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U V Q L Δ v w : PTm 1}

theorem UnitColumn.dimension_height (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    le (p.d * height v p.d) (unitSize p.d p.D v) ∈ theory M x := by
  ipra_derive [pos := a.size_pos ord]
  have h := OrderTactics.one_le_of_mul_left pos
  have d := OrderTactics.one_le_of_mul_right (OrderTactics.one_le_of_mul_left h)
  have D := OrderTactics.one_le_of_mul_right h
  have e := mul_le_mul_left p.d (Common.one_le_mul _ _ d D)
  exact mul_le_mul_right _ (le_congr (Common.mul_one_right _) (mul_assoc _ _ _).eqSymm e)

theorem GaussianRowTest.upper (t : GaussianRowTest M x p U V Q L Δ)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v) :
    le (norm1 (evaluate U V p.d v)) (two * L * unitSize p.d p.D v) ∈ theory M x := by
  have b := RationalRowEvaluation.basis_bound t.realRow t.imagRow t.bound a.integral
  exact ipra_fact [b,h := a.dimension_height ord] => le_trans b (mul_le_mul_left _ h)

theorem GaussianRowTest.product (t : GaussianRowTest M x p U V Q L Δ)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v) (b : UnitColumn M x p w) :
    le (two * norm1 (defect p.E p.d Q U V v w))
      (two * two * Δ * unitSize p.d p.D v * unitSize p.d p.D w) ∈ theory M x := by
  have h := basis_error (ipra_fact [ord] => ord.andE₁.andE₁) (ipra_fact [ord] => ord.andE₂.andE₁)
    t.realRow t.imagRow t.error a.integral b.integral
  ipra_derive [h,xv := a.dimension_height ord,xw := b.dimension_height ord]
  exact le_trans h (Common.mul_le_mul (mul_le_mul_left _ xv) xw)

#print axioms UnitColumn.dimension_height
#print axioms GaussianRowTest.upper
#print axioms GaussianRowTest.product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
