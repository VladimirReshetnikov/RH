import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagTranslation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

/-! # Every paired shift translates the product on the image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1} {k u v w : PTm 1}
open private address_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

theorem shifted_product (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x) (hu : b.Live M x u) :
    (b.times k (b.shifted T m b.principal) u ≐ b.shifted T m u) ∈ theory M x := by
  have it := ipra_fact [pair] => pair.andE₁
  have hm := ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁
  have f := p.shift ord (principal_live ord) hu it hm
  ipra_derive [f,g := left_unit ord p hu]
  exact f.eqTrans (address_congr b.E b.e b.d b.D T m g)

theorem ProductCongruence.respects (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (p : ClassPresentations M x b.E b.e b.d b.D k)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x) : b.Respects M x T m := by
  intro u v hu hv eq
  have ha := shifted_live ord pair (principal_live ord)
  have l := b.label_congr (shifted_product ord p pair hu)
  have r := b.label_congr (shifted_product ord p pair hv)
  exact ipra_fact [l,r,f := c ha hu hv eq] => l.eqSymm.eqTrans (f.eqTrans r)

theorem ProductCongruence.translates (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (p : ClassPresentations M x b.E b.e b.d b.D k)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x) :
    b.Translates M x (b.productTag k b.F) (b.productTag k b.G) T m := by
  intro a u w ha hu hw hit
  have f := (produces_product ord p ha hu hw).mp hit
  have g := c.respects ord p pair _ _ hw (p.active ord ha hu) f
  have it := ipra_fact [pair] => pair.andE₁
  have hm := ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁
  have t := b.label_congr (p.shift ord ha hu it hm)
  exact (produces_product ord p (shifted_live ord pair ha) hu (shifted_live ord pair hw)).mpr
    (ipra_fact [g,t] => g.eqTrans t.eqSymm)

#print axioms shifted_product
#print axioms ProductCongruence.respects
#print axioms ProductCongruence.translates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
