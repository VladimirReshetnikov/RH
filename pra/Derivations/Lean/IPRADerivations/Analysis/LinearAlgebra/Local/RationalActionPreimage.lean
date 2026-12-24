import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicInverseAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct

/-! # Compute the action on an ideal by inverse image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (backAction back_integer back_matrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLatticePreimage (basis preimage_mem_iff)
open RationalMatrixAlgebra (matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n A X Y : PTm 1}

/-- The image of an ideal under the action, computed by pulling back along its inverse. -/
def actionIdeal (p : OrderProgram) (S n A : PTm 1) :=
  basis A (backAction S p.d n) p.d p.d

theorem PeriodicAction.inverse_integral (t : PeriodicAction M x p S n) :
    integerRect (backAction S p.d n) p.d p.d ∈ theory M x :=
  ipra_fact [is' := t.integral] => back_integer n is'

theorem PeriodicAction.ideal (t : PeriodicAction M x p S n) (a : fullIdeal p.E A p.d ∈ theory M x) :
    fullIdeal p.E (actionIdeal p S n A) p.d ∈ theory M x := by
  refine preimage_ideal (p := p) (q := p) t.source t.source a t.inverse_integral ?_
  intro X
  ipra_derive [ord := t.source,act := t.action,hn := t.positive,per := t.period]
  exact back_matrix ord.andE₁.andE₁ act hn per X

theorem PeriodicAction.pull (t : PeriodicAction M x p S n) (a : fullIdeal p.E A p.d ∈ theory M x)
    (y : InIdeal M x (actionIdeal p S n A) p.d Y) :
    InIdeal M x A p.d (matMul (backAction S p.d n) Y p.d p.d one) := by
  refine ⟨ipra_fact [it := t.inverse_integral,iy := y.integral] => integer_mul it iy,?_⟩
  ipra_derive [ord := t.source,it := t.inverse_integral,a,iy := y.integral,my := y.member]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  exact (preimage_mem_iff it a.andE₁ a.andE₂.andE₁ hd hd iy).iffMp my

#print axioms PeriodicAction.inverse_integral
#print axioms PeriodicAction.ideal
#print axioms PeriodicAction.pull

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
