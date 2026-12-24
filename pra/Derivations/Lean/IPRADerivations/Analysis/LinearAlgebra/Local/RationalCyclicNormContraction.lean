import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct

/-! # A cyclic norm belongs to the contraction of the input ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matMul matEq_symm)
open RationalCosetCode (latticeMem latticeMem_congr)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n X B J : PTm 1}

theorem CyclicInclusion.norm_in_ideal (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E B p.d ∈ theory M x) (z : InIdeal M x B p.d X) :
    InIdeal M x B p.d (matMul (transportMatrix q p I)
      (inst2 (cyclicReader p q (transportMatrix p p S) P n) X (var 0)) p.d q.d one) := by
  have d := c.cyclic.descent
  have iy := c.cyclic.relativeNorm.integral z.integral
  have ii := (c.inclusion.matrix c.law).1
  have iz := ipra_fact [ii,iy] => integer_mul ii iy
  refine ⟨iz,?_⟩
  ipra_derive [ord := d.source,b,is' := d.integral,hn := d.positive,ix := z.integral,
    mx := z.member,iz,eq := c.norm_image z.integral,iu := (d.product z.integral).1]
  exact latticeMem_congr b.andE₁ b.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iu iz
    (matEq_symm eq) (orbitProduct_member ord b is' hn ix mx)

theorem CyclicInclusion.norm_contraction (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E B p.d ∈ theory M x)
    (contract : ∀ {Y}, integerRect Y q.d one ∈ theory M x →
      latticeMem B p.d (matMul (transportMatrix q p I) Y p.d q.d one) ∈ theory M x →
      latticeMem J q.d Y ∈ theory M x)
    (z : InIdeal M x B p.d X) :
    latticeMem J q.d (inst2 (cyclicReader p q (transportMatrix p p S) P n) X (var 0)) ∈ theory M x :=
  contract (c.cyclic.relativeNorm.integral z.integral) (c.norm_in_ideal b z).member

#print axioms CyclicInclusion.norm_in_ideal
#print axioms CyclicInclusion.norm_contraction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
