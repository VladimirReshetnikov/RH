import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicContractionIndex

/-! # Projection of fixed ideal members and inclusion of contracted members -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integer_mul)
open RationalLatticePreimage (preimage_mem_iff)
open RationalMatrixAlgebra (matEq matMul matEq_symm)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n L X Y : PTm 1}

theorem CyclicInclusion.contract_fixed (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E L p.d ∈ theory M x) (z : InIdeal M x L p.d X)
    (fix : matEq (matMul (transportMatrix p p S) X p.d p.d one) X p.d one ∈ theory M x) :
    InIdeal M x (contractedIdeal p q I L) q.d (transportValue p q P X) := by
  have h := c.cyclic.descent
  have iy := (h.projection.value z.integral (h.projects z.integral fix)).1
  have ii := ipra_fact [iv := (c.inclusion.matrix c.law).1,iy] => integer_mul iv iy
  have eq := ipra_fact [back := c.fixed_image z.integral fix] => matEq_symm back
  exact ⟨iy,c.contract_member b iy (z.congr h.source b ii eq).member⟩

theorem CyclicInclusion.include_contracted (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (z : InIdeal M x (contractedIdeal p q I L) q.d Y) :
    InIdeal M x L p.d (matMul (transportMatrix q p I) Y p.d q.d one) := by
  have h := c.cyclic.relativeNorm
  have iv := (c.inclusion.matrix c.law).1
  refine ⟨ipra_fact [iv,iy := z.integral] => integer_mul iv iy,?_⟩
  ipra_derive [op := h.source,oq := h.target,iv,b,iy := z.integral,my := z.member]
  exact (preimage_mem_iff iv b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
    oq.andE₂.andE₂.andE₂.andE₂ iy).iffMp my

#print axioms CyclicInclusion.contract_fixed
#print axioms CyclicInclusion.include_contracted

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
