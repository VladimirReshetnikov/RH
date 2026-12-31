import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFirstCover

/-! # The ordinary RH inequality with exhaustive lists at all stages

Only the numerical bounds and principal-level inclusion are required
from the stage parameters. The original input can be any term of the
generator. In the final inequality it is the first projection. -/

set_option autoImplicit false
set_option maxHeartbeats 4950000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous simultaneous_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryMovingTrace (FamilyBounds movingRelation)
open NearRowsCofinal (cutoffCoordinate)
open RHEndpointUnit (cutoff)

def stageBounds (F : TransportLevel) (d X U c N : PTm 1) :=
  ∀ (M : PRAModel) (z : M.V), Generated M z → ∀ y, dominatesAt M z y →
    FamilyBounds M z F d X U c (inst1 N y) y

def unitClassAtStages (R : PTm 3) (N : PTm 1) : Prop :=
  let q := (ordinary cutoff).actual cutoff cutoff
  let y := fstT (var 0 : PTm 1)
  ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z y →
    Simultaneous M z R (inst1 N y) (sndT (var 0)) y →
      (unitClassTest q one).subst ![y] ∈ theory M z

variable {F : TransportLevel} {d X U c N : PTm 1}

theorem eventual_unit_iff_stages (L V : PTm 2) (bounds : stageBounds F d X U c N) :
    (∃ k, eventualUnitClass k) ↔ unitClassAtStages (movingRelation F L V d X U c) N := by
  let : Inhabited (PTm 1) := ⟨zero⟩
  let q := (ordinary cutoff).actual cutoff cutoff
  refine simultaneous_iff cutoffCoordinate queryBound directed (movingRelation F L V d X U c)
    N ?_ ?_ (P := unitClassTest q one) (le_QF _ _)
  · intro M x g hi
    have dom : dominatesAt M x (var 0) := by
      intro k
      rw [inst1_var,inst1_var]
      exact hi k
    have h := bounds M x g (var 0) dom
    rw [inst1_var] at h
    exact (h.labels L V).joint
  intro M z g hi t ht i
  exact ((bounds M z g (fstT (var 0)) hi).labels L V t ht i).laws

theorem rh_of_unit_class_at_stages (L V : PTm 2) (bounds : stageBounds F d X U c N)
    (h : unitClassAtStages (movingRelation F L V d X U c) N) : RHDerivable := by
  obtain ⟨k,proof⟩ := (eventual_unit_iff_stages L V bounds).mpr h
  exact rh_of_eventual_unit_class k proof

#print axioms eventual_unit_iff_stages
#print axioms rh_of_unit_class_at_stages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
