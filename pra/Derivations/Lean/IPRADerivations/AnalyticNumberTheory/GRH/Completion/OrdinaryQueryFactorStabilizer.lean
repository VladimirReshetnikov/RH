import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryNormFactor

/-! # Stabilizing the two principal marks

The frame of the product relative to its assigned representative
is integral and fixes every row of the repeated conjugate factor.
The auxiliary rank is the one used in the point program. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (productFrame product_frame)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.Jacobi (normSlots)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)

namespace PrincipalSlots

def leftMatrix (x i : PTm 1) := firstMatrix normSlots x (inst1 (input first) x) i
def rightMatrix (x i : PTm 1) := secondMatrix normSlots x (inst1 (input second) x) i

def stabilizes (p x A B V : PTm 1) :=
  productFrame (inst1 p x) (inst1 conjugate x) (auxiliaryRank (inst1 cutoffCoordinate x)) (degree x) A B V

end PrincipalSlots

open PrincipalSlots (first second leftMatrix rightMatrix groupSize productIndex stabilizes)

variable {M : PRAModel} {z : M.V} {x i k : PTm 1}

theorem dominatesAt.group_stabilizers (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    let v := productIndex x i k
    (stabilizes first x (leftMatrix x i) (leftMatrix x k) (leftMatrix x v) ⋏
      stabilizes second x (rightMatrix x i) (rightMatrix x k) (rightMatrix x v)) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have dim := hi.principal_parameters.2.2
  have norm := hi.principal_norm
  have loc := hi.slot_families
  have l := hi.assigned_local loc g
  have r := hi.assigned_local loc h
  have v := hi.assigned_local loc (hi.group_product g h)
  have a := hi.group_components i
  have b := hi.group_components k
  have c := hi.group_components (productIndex x i k)
  have eq := hi.group_agreement g h
  dsimp only at norm ⊢
  ipra_derive [bd,dim,norm,l,r,v,a,b,c,eq]
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  exact .andI (product_frame bd.andE₁ (tr.weaken (List.nil_subset _)) norm.andE₂
    l.andE₁ r.andE₁ v.andE₁ dim a.andE₁ b.andE₁ c.andE₁ eq.andE₁)
    (product_frame bd.andE₂.andE₁ (tr.weaken (List.nil_subset _)) norm.andE₂
      l.andE₂ r.andE₂ v.andE₂ dim a.andE₂ b.andE₂ c.andE₂ eq.andE₂)

#print axioms dominatesAt.group_stabilizers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
