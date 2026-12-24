import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeList

/-! # One order for all prime cutoffs

The generated-model test applies to every named positive modulus.
In particular it supplies local maximality for every Euler table
formed with the new multiplication law. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 960000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}

structure OrderProgram.Maximal (p : OrderProgram) (M : PRAModel) (x : M.V) : Prop where
  data : orderData p.E p.e p.d p.D ∈ theory M x
  test : ∀ m, le one m ∈ theory M x → MaximalAt M x p.E p.d m

theorem OrderProgram.enlarged_maximal (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    p.enlarged.Maximal M x := by
  refine ⟨ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord, ?_⟩
  intro m hm B T b it h
  exact ipra_fact [ord,b,it,hm,h] => OrderProgram.maximal_test (p := p) ord b it hm h

theorem ClassTable.maximal_of_all {b : ClassTable}
    (test : ∀ m, le one m ∈ theory M x → MaximalAt M x b.E b.d m) :
    b.MaximalBelow M x := by
  intro m hp _
  exact test m (ipra_fact [hp] => le_of_lt hp.andE₁)

#print axioms OrderProgram.enlarged_maximal
#print axioms ClassTable.maximal_of_all

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
