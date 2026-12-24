import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportRetraction

/-! # The lifted inclusion returns the cyclic product of a projected norm -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n X : PTm 1}

structure CyclicInclusion (M : PRAModel) (x : M.V) (p q : OrderProgram) (S P I n : PTm 1) : Prop where
  cyclic : CyclicExtension M x p q S P n
  inclusion : UnitalTransport M x q p I
  law : ∀ X, preservesAction q p I X ∈ theory M x
  retract : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    matEq (matMul I (matMul P X q.d p.d one) p.d q.d one) X p.d one ∈ theory M x

theorem CyclicInclusion.fixed_image (c : CyclicInclusion M x p q S P I n)
    (ix : integerRect X p.d one ∈ theory M x)
    (fix : matEq (matMul (transportMatrix p p S) X p.d p.d one) X p.d one ∈ theory M x) :
    matEq (matMul (transportMatrix q p I) (transportValue p q P X) p.d q.d one)
      X p.d one ∈ theory M x := by
  have proj := c.cyclic.projection
  have gen := c.cyclic.generator
  have law := action_of_respects (p := p) gen.source c.cyclic.action
  have ig := ipra_fact [op := gen.source,ix] =>
    integer_mul (OrderProgram.basis_data (p := p) op).andE₁ ix
  have ret := c.retract ig (gen.fixed law fix)
  have forward := (proj.value ix (c.cyclic.descent.projects ix fix)).2
  have back := (c.inclusion.matrix c.law).2.1
  ipra_derive [op := proj.source,oq := proj.target,forward,back,ret]
  exact transport_retraction (p := p) (q := q) op oq forward back ret

theorem CyclicInclusion.norm_image (c : CyclicInclusion M x p q S P I n) (ix : integerRect X p.d one ∈ theory M x) :
    let V := transportMatrix p p S
    matEq (matMul (transportMatrix q p I) (inst2 (cyclicReader p q V P n) X (var 0))
      p.d q.d one) (orbitProduct p.enlarged.E p.enlarged.e V p.d X n) p.d one ∈ theory M x := by
  intro V
  rw [cyclicReader_at]
  obtain ⟨iu,fix⟩ := c.cyclic.descent.product ix
  exact c.fixed_image iu fix

#print axioms CyclicInclusion.fixed_image
#print axioms CyclicInclusion.norm_image

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
