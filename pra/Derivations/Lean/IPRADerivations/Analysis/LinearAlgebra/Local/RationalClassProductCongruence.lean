import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductTags

/-! # One multiplication congruence gives the three local tag laws -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1} {k u v w : PTm 1}

def ProductCongruence (b : ClassImage) (M : PRAModel) (x : M.V) (k : PTm 1) : Prop :=
  ∀ {a u v}, b.Live M x a → b.Live M x u → b.Live M x v →
    (b.label u ≐ b.label v) ∈ theory M x →
    (b.label (b.times k a u) ≐ b.label (b.times k a v)) ∈ theory M x

theorem left_unit (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k) (hu : b.Live M x u) :
    (b.times k b.principal u ≐ u) ∈ theory M x :=
  ipra_fact [f := p.comm ord (principal_live ord) hu,g := p.unit ord hu] => f.eqTrans g

theorem ProductCongruence.laws (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (p : ClassPresentations M x b.E b.e b.d b.D k) :
    b.TagLaws M x (b.productTag k b.F) (b.productTag k b.G) := by
  constructor
  · intro u hu
    apply (produces_product ord p (principal_live ord) hu hu).mpr
    exact b.label_congr (ipra_fact [eq := left_unit ord p hu] => eq.eqSymm)
  · intro a u w ha hu hw hit
    have f := (produces_product ord p ha hu hw).mp hit
    apply (produces_product ord p hu ha hw).mpr
    exact ipra_fact [f,g := b.label_congr (p.comm ord ha hu)] => f.eqTrans g
  · intro a u v w ha hu hv hw eq hit
    have f := (produces_product ord p ha hu hw).mp hit
    apply (produces_product ord p ha hv hw).mpr
    exact ipra_fact [f,g := c ha hu hv eq] => f.eqTrans g

#print axioms left_unit
#print axioms ProductCongruence.laws

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
