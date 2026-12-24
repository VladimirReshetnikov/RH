import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPreimage

/-! # Members of the transported ideal are exactly the images of members -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (back_apply apply_back)
open RationalIntegralBlocks (integer_mul)
open RationalLatticePreimage (preimage_mem_iff)
open RationalMatrixAlgebra (matMul matEq matEq_symm)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n A X Y : PTm 1}

theorem PeriodicAction.push (t : PeriodicAction M x p S n) (a : fullIdeal p.E A p.d ∈ theory M x)
    (u : InIdeal M x A p.d X) :
    InIdeal M x (actionIdeal p S n A) p.d (matMul S X p.d p.d one) := by
  have iy := ipra_fact [is' := t.integral,ix := u.integral] => integer_mul is' ix
  have back := ipra_fact [hn := t.positive,per := t.period] => matEq_symm (back_apply X hn per)
  have iz := ipra_fact [it := t.inverse_integral,iy] => integer_mul it iy
  have z := u.congr t.source a iz back
  refine ⟨iy,?_⟩
  ipra_derive [ord := t.source,it := t.inverse_integral,a,iy,mz := z.member]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  exact (preimage_mem_iff it a.andE₁ a.andE₂.andE₁ hd hd iy).iffMpr mz

theorem PeriodicAction.onto (t : PeriodicAction M x p S n) (a : fullIdeal p.E A p.d ∈ theory M x)
    (y : InIdeal M x (actionIdeal p S n A) p.d Y) :
    ∃ X, InIdeal M x A p.d X ∧ matEq (matMul S X p.d p.d one) Y p.d one ∈ theory M x := by
  refine ⟨_,t.pull a y,?_⟩
  exact ipra_fact [hn := t.positive,per := t.period] => apply_back Y hn per

#print axioms PeriodicAction.push
#print axioms PeriodicAction.onto

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
