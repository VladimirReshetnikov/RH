import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedySelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogNear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenCofinal

/-! Use the single greedy tuple of translates in the eleven-unit scalar
comparison. The rank and count are computed. The two volume estimates
and their rounding and level allowances remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyScalar

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalJoinNearBound (farCutoff rankFraction translateCount roundingReserve levelAllowance
  shortVolumeRow longHeightBudget shortPosHalf shortNegHalf near_scalar_of_height_budget
  near_scalar_at_short_halves)

variable {Γ : List (Fm PTm 1)}

def translates (S : Inputs) (n t M v s : PTm 1) :=
  SpreadGreedySelection.steps M (conductor S.leftModulus n) (farCutoff S n t) v s

def labels (S : Inputs) (n t M : PTm 1) (q : PTm 2) (v s y : PTm 1) :=
  SpreadGreedySequence.history q (translates S n t M v s) y

def rank (S : Inputs) (n t M : PTm 1) (q R : PTm 2) (v s y : PTm 1) :=
  inst2 R (labels S n t M q v s y) y

def data (S : Inputs) (n t M : PTm 1) (q R P : PTm 2) (v d s f Z H V y : PTm 1) :=
  SpreadGreedySelection.conditions q R P M (conductor S.leftModulus n) (farCutoff S n t)
    v d s f Z H V y

theorem selection (S : Inputs) (n t M : PTm 1) (q R P : PTm 2) (v d s f Z H V y : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n) (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] data S n t M q R P v d s f Z H V y) :
    let r := rank S n t M q R v s y
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ le one r ⋏ le r v ⋏
      translateCount S n t M (translates S n t M v s) s v := by
  intro r
  have fit := SpreadWeightLogNear.far_cutoff_guards S n t srcF srcG large
  exact SpreadGreedySelection.select q R P M _ _ v d s f Z H V y
    hM fit.andE₂.andE₁ fit.andE₁ fit.andE₂.andE₂ obs

theorem scalar (S : Inputs) (t M : PTm 1) (q R P : PTm 2) (v d s f Z H V y : PTm 1)
    (height vp vm gp gm eu el lev : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] data S cutoffCoordinate t M q R P v d s f Z H V y) :
    let n := cutoffCoordinate
    let r := rank S n t M q R v s y
    (Γ ⊢[PRAAx] roundingReserve S n t M r eu el) →
    (Γ ⊢[PRAAx] levelAllowance S n t M lev) →
    (Γ ⊢[PRAAx] shortVolumeRow S n t M r height vp vm gp gm eu) →
    (Γ ⊢[PRAAx] longHeightBudget S n t M lev r v height vp vm gp gm (translates S n t M v s) s el) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n r reserve level upper lower
  ipra_rcases selection S n t M q R P v d s f Z H V y srcF srcG large hM obs as ⟨frac,hr,hv,count⟩
  exact near_scalar_of_height_budget S n t M r v height vp vm gp gm eu el lev _ s
    srcF srcG large hM hr hv frac count reserve level upper lower

theorem scalar_short (S : Inputs) (t M : PTm 1) (q R P : PTm 2) (v d s f Z H V y : PTm 1)
    (height gp gm eu el lev : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] data S cutoffCoordinate t M q R P v d s f Z H V y) :
    let n := cutoffCoordinate
    let r := rank S n t M q R v s y
    (Γ ⊢[PRAAx] roundingReserve S n t M r eu el) →
    (Γ ⊢[PRAAx] levelAllowance S n t M lev) →
    (Γ ⊢[PRAAx] longHeightBudget S n t M lev r v height
      (shortPosHalf S n t M r height gp eu) (shortNegHalf S n t M r gm) gp gm
      (translates S n t M v s) s el) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n r reserve level lower
  ipra_rcases selection S n t M q R P v d s f Z H V y srcF srcG large hM obs as ⟨frac,hr,hv,count⟩
  exact near_scalar_at_short_halves S n t M r v height gp gm eu el lev _ s
    srcF srcG large hM hr hv frac count reserve level lower

#print axioms scalar
#print axioms scalar_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyScalar
