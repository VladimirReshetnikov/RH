import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLogReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogNear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! On the actual near and far sources, one index charge is positive
and costs at most a hundredth of the scalar loss. This pays both a
level charge and rounding errors proportional to the selected rank. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalAmountReserve

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeModelGuard (totient_positive)
open DecayGridConcrete (scalarAt_var)
open EffectiveIndexPayment (indexCharge errorUnit)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount fixed_place_ratio radix_room)
open PrimeRemainderHarmonicBound (remainderDen)
open PrimeRemainderOneSidedTransfer (ordinary_cutoff_denominator_positive)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalJoinComparison (lossWeight lossScale)
open TerminalJoinNearBound
  (farCutoff charge loss placeCount baseLogNum baseLogDen roundingReserve levelAllowance)

variable {Γ : List (Fm PTm 1)}

private theorem payment (A B F Z : PTm 1)
    (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F)
    (hZ : Γ ⊢[PRAAx] le one Z) (hB : Γ ⊢[PRAAx] le (num 100*F) B) :
    let e := indexCharge one one A B F Z
    Γ ⊢[PRAAx] le one e ⋏ le (num 100*e) ((A*pw B (num 4))*Z) := by
  intro e
  have pos : Γ ⊢[PRAAx] le one B := le_trans (by ipra_pos) hB
  refine .andI (by ipra_pos using [e,indexCharge,errorUnit]) ?_
  unfold e indexCharge errorUnit
  ipra_rw [show Γ ⊢[PRAAx] pw B (num 4) ≐ pw B (num 3)*B from pw_succ B (num 3)]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (A*pw B (num 3)*Z) hB)

variable (s : Inputs) (n t M : PTm 1)

def level := charge s n t M one one
def error (r : PTm 1) := two*(r*level s n t M)

theorem funded (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le one (level s n t M) ⋏ le (num 100*level s n t M) (loss s n t M) := by
  let d := atNear s n t
  let N := farCutoff s n t
  let x : PTm 1 := var 0
  let u := placeCount s n t
  let c := totalPlaceCount n
  let f := originalSource d s.leftModulus
  let g := originalSource d s.rightModulus
  have near : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have hn : Γ ⊢[PRAAx] le one n := le_trans (pw_one_le Common.one_le_two _) near
  have hu : Γ ⊢[PRAAx] le one u := (fixed_place_ratio s n t near (radix_room s n t large)).andE₁
  have hc : Γ ⊢[PRAAx] le one c := by
    ipra_pos using [c,totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  ipra_rcases far_cutoff_guards s n t srcF srcG large as ⟨far,hq,supported⟩
  have hN : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two far
  have left : Γ ⊢[PRAAx] le one (scalarAt s.leftModulus x) := by
    rw [scalarAt_var]
    exact srcF.andE₁
  have right : Γ ⊢[PRAAx] le one (scalarAt s.rightModulus x) := by
    rw [scalarAt_var]
    exact srcG.andE₁
  have phi := totient_positive (scalarAt s.leftModulus x) left
  have hA : Γ ⊢[PRAAx] le one (lossWeight d c n) := Common.one_le_mul _ _ phi hc
  have cutoff : Γ ⊢[PRAAx] le one (scalarAt n x) := by rw [scalarAt_var]; exact hn
  have hD : Γ ⊢[PRAAx] le one (remainderDen (nearSource d n) x) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ phi cutoff)
      (factorial_positive _)) (factorial_positive _)
  have hZ : Γ ⊢[PRAAx] le one (lossScale d u c n) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hu)
      (ordinary_cutoff_denominator_positive f.arithmetic N x hN left))
      (ordinary_cutoff_denominator_positive g.arithmetic N x hN right)
  have log := TerminalLogReserve.log_reserve M (conductor s.leftModulus n) N hM hq far supported
  exact payment (lossWeight d c n) (baseLogNum s n t M) (baseLogDen s n t M)
    (lossScale d u c n) hA log.andE₁ hZ log.andE₂

theorem allowances (r : PTm 1) (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M) (hr : Γ ⊢[PRAAx] le one r) :
    let E := error s n t M r
    Γ ⊢[PRAAx] le two E ⋏ roundingReserve s n t M r E E ⋏
      levelAllowance s n t M (level s n t M) := by
  intro E
  ipra_rcases funded s n t M srcF srcG large hM as ⟨pos,pay⟩
  unfold roundingReserve levelAllowance
  ipra_split!
  · exact le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left two (Common.one_le_mul _ _ hr pos))
  · ipra_le! with [mul_le_mul_left r pay] using [E,error]
  · ipra_le! with [pay]

#print axioms funded
#print axioms allowances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalAmountReserve
