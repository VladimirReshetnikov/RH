import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizes
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1Defect

/-! # Scaled evaluation using Gaussian integers -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)
open GaussianL1 (norm1)
open ComplexLogarithmRemainder (mul scale)
open GaussianRootAlgebra (sub)

def gaussianSizes (g : PTm 4) (Q R U η : PTm 1) : PlaceSizes :=
  ⟨norm1 g,Q,R,U,η⟩

theorem gaussianSizes_at (g : PTm 4) (Q R U η i j v : PTm 1) :
    (gaussianSizes g Q R U η).atCell i j v = norm1 (inst4 g i j v (var 0)) := by
  simp only [gaussianSizes,PlaceSizes.atCell,inst4,GaussianL1.subst_norm1]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q Q R U η : PTm 1}

/-- Apply one error bound to the two directions of the product comparison.
The evaluations can use arbitrary signed representatives. -/
theorem gaussian_comparison (g : PTm 4)
    (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x) (hu : le one U ∈ theory M x)
    (small : ∀ {v i j}, UnitColumn M x p v → lt i n ∈ theory M x → lt j q ∈ theory M x →
      le (norm1 (inst4 g i j v (var 0))) (U * unitSize p.d p.D v) ∈ theory M x)
    (large : ∀ {v}, UnitColumn M x p v →
      ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
        le (R * unitSize p.d p.D v) (norm1 (inst4 g i j v (var 0))) ∈ theory M x)
    (err : ∀ {v w i j}, UnitColumn M x p v → UnitColumn M x p w →
      lt i n ∈ theory M x → lt j q ∈ theory M x →
      le (two * norm1 (sub (scale Q (inst4 g i j (algMul p.E p.d v w) (var 0)))
        (mul (inst4 g i j v (var 0)) (inst4 g i j w (var 0)))))
        (η * unitSize p.d p.D v * unitSize p.d p.D w) ∈ theory M x) :
    PlaceComparison M x p n q (gaussianSizes g Q R U η) := by
  refine ⟨hq,hr,hu,?_,?_,?_,?_⟩
  · simp only [gaussianSizes_at]
    exact small
  · simp only [gaussianSizes_at]
    exact large
  · intro v w i j a b hi hj
    simp only [gaussianSizes_at]
    exact ipra_fact [e := err a b hi hj] => GaussianL1.scaled_product e
  · intro v w i j a b hi hj
    simp only [gaussianSizes_at]
    exact ipra_fact [e := err a b hi hj] => GaussianL1.scaled_factors e

#print axioms gaussianSizes_at
#print axioms gaussian_comparison

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
