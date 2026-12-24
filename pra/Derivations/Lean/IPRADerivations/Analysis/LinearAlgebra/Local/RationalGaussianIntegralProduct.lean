import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1Defect

/-! # Bounding the Gaussian evaluation of a product of integral columns -/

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
open RationalRowEvaluation (evaluate basis_error)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U V Q L Δ v w : PTm 1}

theorem GaussianRowTest.integral_product (t : GaussianRowTest M x p U V Q L Δ)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (iv : integerRect v p.d one ∈ theory M x) (iw : integerRect w p.d one ∈ theory M x) :
    le (Q * norm1 (evaluate U V p.d (algMul p.E p.d v w)))
      (two * norm1 (evaluate U V p.d v) * norm1 (evaluate U V p.d w) +
        two * two * Δ * p.d * height v p.d * (p.d * height w p.d)) ∈ theory M x := by
  have err := basis_error (ipra_fact [ord] => ord.andE₁.andE₁) (ipra_fact [ord] => ord.andE₂.andE₁)
    t.realRow t.imagRow t.error iv iw
  ipra_derive [err]
  exact GaussianL1.scaled_product
    (le_congr (.eqRefl _) (congrMul (mul_assoc _ _ _).eqSymm (.eqRefl _)) err)

#print axioms GaussianRowTest.integral_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
