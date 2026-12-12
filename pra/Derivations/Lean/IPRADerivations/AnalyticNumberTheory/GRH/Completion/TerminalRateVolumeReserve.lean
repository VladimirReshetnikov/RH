import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeScale

/-! The part of the original scalar allowance retained after the
two-mesh comparison covers eleven cubic fees per selected column
and the four fixed numerator units. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeReserve

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalAmountReserve (level funded)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (amounts errorUnit)
open TerminalRateCancellation (keep)
open TerminalRateClearing (common)

variable {Γ : List (Fm PTm 1)}

def retained (s : Inputs) (x t B : PTm 1) :=
  let z := data s x t B zero
  common s x t*keep (errorUnit (atNear s x t) (length z.places) (totalPlaceCount x) x z.baseLogNum)

private theorem spend (r ℓ C E : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hℓ : Γ ⊢[PRAAx] le one ℓ)
    (hE : Γ ⊢[PRAAx] le two E) (room : Γ ⊢[PRAAx] le (num 100*ℓ) (C*E)) :
    Γ ⊢[PRAAx] le (num 11*r*ℓ+num 4) (r*(C*keep E)) := by
  have upper : Γ ⊢[PRAAx] lt (two*E) (num 3*succ (keep E)) := Division.lt_mul_succ_quo (Common.succ_pos two)
  have bound : Γ ⊢[PRAAx] le E (num 3*keep E) := by
    ipra_le! with [upper,hE] using [lt]
  have paid := le_trans room (mul_le_mul_left C bound)
  have unit := Common.one_le_mul _ _ hr hℓ
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) two)
  ipra_le! with [mul_le_mul_left r paid,mul_le_mul_left (num 12) unit]

theorem cofinal (s : Inputs) (x t B r : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le (num 11*r*level s x t B+num 4) (r*retained s x t B) := by
  let cfg := atNear s x t
  let z := data s x t B zero
  let u := length z.places
  let c := totalPlaceCount x
  let q := phi s.leftModulus
  let L := z.baseLogNum
  let E := errorUnit cfg u c x L
  have pay := funded s x t B srcF srcG large hB
  have read := (amounts (Γ := Γ) cfg u c x z.lifts z.baseLogDen L right).andE₂.andE₂
  have small : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have hx : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le Common.one_le_two _) small
  have hq := totient_positive s.leftModulus srcF.andE₁
  have hc : Γ ⊢[PRAAx] le one c := by
    ipra_pos using [c,totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have far := far_cutoff_guards s x t srcF srcG large
  have logs := TerminalLogReserve.log_reserve B z.conductor z.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL : Γ ⊢[PRAAx] le two L := le_trans
    (le_trans (by ipra_le!) (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ logs.andE₁)))
    logs.andE₂
  have rest : Γ ⊢[PRAAx] le one (c*(q*q)*(x*fact x)*(z.far*fact z.far)*fact (harmonicHorizon cfg)) := by
    have hn : Γ ⊢[PRAAx] le one z.far := le_trans Common.one_le_two far.andE₁
    have hq' : Γ ⊢[PRAAx] le one q := hq
    have hp (v : PTm 1) : Γ ⊢[PRAAx] le one (fact v) := OrderTactics.factF_one_le _ _
    ipra_pos [hc,hq',hx,hn,hp x,hp z.far,hp (harmonicHorizon cfg)]
  have hE : Γ ⊢[PRAAx] le two E :=
    le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul rest
      (le_trans hL (le_base_pw (Common.one_le_succ (num 3)))))
  exact spend r (level s x t B) (common s x t) E hr pay.andE₁ hE
    (le_congr (.eqRefl _) read pay.andE₂)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeReserve
