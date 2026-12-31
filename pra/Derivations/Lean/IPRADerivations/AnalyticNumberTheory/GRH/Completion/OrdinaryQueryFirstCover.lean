import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitEndpoint
import IPRADerivations.Foundations.GeneratedModels.FirstCoverMaximum

/-! # Using an exhaustive list of representatives in the ordinary RH test

The extra cutoff may occur in the list and in every query made to the list.
The required inequality still refers only to the original input. The bound
on the number of representatives is needed before adjoining the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 4950000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Capped Laws Stable stable_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open RHEndpointUnit (cutoff)

def dominatesAt (M : PRAModel) (z : M.V) (y : PTm 1) :=
  ∀ k, le (inst1 (queryBound k) y) (inst1 cutoffCoordinate y) ∈ theory M z

structure CoverControl (R : PTm 3) : Prop where
  bounded : ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x → Capped M x R (var 0)
  laws : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (fstT (var 0)) →
    ∀ n, Laws M z R n (fstT (var 0))

def unitClassWithCover (R : PTm 3) : Prop :=
  let q := (ordinary cutoff).actual cutoff cutoff
  let y := fstT (var 0 : PTm 1)
  ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z y →
    Stable M z R (sndT (var 0)) y → (unitClassTest q one).subst ![y] ∈ theory M z

theorem eventual_unit_iff_cover {R : PTm 3} (control : CoverControl R) :
    (∃ k, eventualUnitClass k) ↔ unitClassWithCover R := by
  let : Inhabited (PTm 1) := ⟨zero⟩
  let q := (ordinary cutoff).actual cutoff cutoff
  exact stable_iff cutoffCoordinate queryBound directed R control.bounded control.laws
    (P := unitClassTest q one) (le_QF _ _)

theorem rh_of_unit_class_with_cover {R : PTm 3} (control : CoverControl R)
    (h : unitClassWithCover R) : RHDerivable := by
  obtain ⟨k,proof⟩ := (eventual_unit_iff_cover control).mpr h
  exact rh_of_eventual_unit_class k proof

#print axioms eventual_unit_iff_cover
#print axioms rh_of_unit_class_with_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
