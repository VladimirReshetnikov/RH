import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitClassTest
import IPRADerivations.Foundations.GeneratedModels.UniformBound

/-! # Ordinary RH from one natural class-sum inequality

The initial precision is one and the price determines all other
sampling parameters. A single arithmetic proof beyond a query
bound suffices. The bound may depend on the query coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 4950000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open RHEndpointUnit (cutoff)

def eventualUnitClass (k : PTm 1) : Prop :=
  let q := (ordinary cutoff).actual cutoff cutoff
  [le (queryBound k) cutoffCoordinate] ⊢[PRAAx] unitClassTest q one

def unitClassModels : Prop :=
  let q := (ordinary cutoff).actual cutoff cutoff
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    unitClassTest q one ∈ theory M x

theorem eventual_unit_iff_models : (∃ k, eventualUnitClass k) ↔ unitClassModels := by
  let : Inhabited (PTm 1) := ⟨zero⟩
  let q := (ordinary cutoff).actual cutoff cutoff
  exact LeanProofs.IPRA.Foundations.GeneratedModels.uniform_bound_iff cutoffCoordinate queryBound
    directed (P := unitClassTest q one) (le_QF _ _)

theorem rh_of_unit_class_at_cutoff (h : unitClassModels) : RHDerivable := by
  apply rh_of_unit_principal_at_cutoff
  intro q M x gen dom
  ipra_derive [guard := dom.ordinary_supply cutoff,paid := h M x gen dom]
  exact (unit_net_iff_class q one (le_add_left _ _) guard (le_refl _)).mpr paid

theorem rh_of_eventual_unit_class (k : PTm 1) (h : eventualUnitClass k) : RHDerivable :=
  rh_of_unit_class_at_cutoff (eventual_unit_iff_models.mp ⟨k,h⟩)

#print axioms eventual_unit_iff_models
#print axioms rh_of_unit_class_at_cutoff
#print axioms rh_of_eventual_unit_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
