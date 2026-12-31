import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotLookup

/-! # The actual product agrees with the product representative on the marked rows

The representative at the product index is computed by the same
tuple program as the two factors. Comparing all labels at once
removes the arbitrary row and label from the conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (code_valid)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames (moved_tuples)
open ModularArithmetic.Jacobi (normSlots factorAgreement norm_product)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (trace_basis_at_level)

namespace PrincipalSlots

def agrees (p x i k : PTm 1) :=
  factorAgreement (inst1 p x) (inst1 conjugate x) (inst1 width x) (degree x)
    (component p x i) (component p x k) (component p x (productIndex x i k))

end PrincipalSlots

open PrincipalSlots (input first second firstMatrix secondMatrix component places_dimension
  groupSize families tests productIndex agrees)

variable {M : PRAModel} {z : M.V} {x i k : PTm 1}

theorem dominatesAt.group_components (hi : dominatesAt M z x) (i : PTm 1) :
    (component first x i ≐ firstMatrix normSlots x (inst1 (input first) x) i ⋏
      component second x i ≐ secondMatrix normSlots x (inst1 (input second) x) i) ∈ theory M z :=
  hi.principal_read _ _

theorem dominatesAt.group_agreement (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    (agrees first x i k ⋏ agrees second x i k) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have q := hi.slot_families
  have r := hi.slot_tests
  have d := hi.slot_lookups
  have a := hi.group_components i
  have b := hi.group_components k
  have c := hi.group_components (productIndex x i k)
  dsimp only [families] at q
  dsimp only [tests] at r
  dsimp only [PrincipalSlots.lookup] at d
  unfold groupSize at g h
  ipra_derive [bd,q,r,d,a,b,c,g,h]
  ipra_obtain ⟨hp,hq,hm,pl,ql⟩ := bd
  have u := code_valid g
  have v := code_valid h
  have prod := moved_tuples hp.andE₁ hq.andE₁ g h
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  exact .andI (norm_product hp hm pl (tr.weaken (List.nil_subset _)) (places_dimension x)
    d.andE₁ q.andE₁ r.andE₁ u.andE₁ v.andE₁ prod.andE₁ a.andE₁ b.andE₁ c.andE₁)
    (norm_product hq hm ql (tr.weaken (List.nil_subset _)) (places_dimension x)
      d.andE₂ q.andE₂ r.andE₂ u.andE₂ v.andE₂ prod.andE₂ a.andE₂ b.andE₂ c.andE₂)

#print axioms dominatesAt.group_components
#print axioms dominatesAt.group_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
