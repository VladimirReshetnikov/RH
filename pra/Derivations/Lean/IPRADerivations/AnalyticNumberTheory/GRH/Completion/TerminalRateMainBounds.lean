import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateMainAmount

/-! Bounds on the main debit with no remaining place list or jet
observations on either side of the interval. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMainBounds

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (amount)
open TerminalRateLevel (normalize)

variable {Γ : List (Fm PTm 1)}

private theorem upper (u f b w A m k F E Δ : PTm 1)
    (hu : Γ ⊢[PRAAx] le u f) (hw : Γ ⊢[PRAAx] le w b)
    (high : Γ ⊢[PRAAx] le Δ (num 30*(F*E*(u*b+monus f u*w)*A))) :
    Γ ⊢[PRAAx] le (m*k*Δ) (num 30*m*k*f*b*F*E*A) := by
  have cap : Γ ⊢[PRAAx] le (u*b+monus f u*w) (f*b) := by
    ipra_le! with [mul_le_mul_left (monus f u) hw,congrMul (eq_add_of_le hu) (Prf.eqRefl b)]
  have paid := mul_le_mul_left (num 30*F*E*A) cap
  exact le_trans (mul_le_mul_left (m*k) (le_trans high (le_congr (by ipra_ring) (.eqRefl _) paid)))
    (by ipra_le!)

theorem at_level (s : Inputs) (x t B seed M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t (normalize s x seed)) L) :
    let D := normalize s x seed
    let z := data s x t B (level s x t D)
    let f := fullCount s.leftModulus x
    let b := z.base
    let A := logNum M (fact L) b
    let E := levelPower f
    let S := fact z.far
    let main := z.lifts*z.rank*amount s x t B D M L
    Γ ⊢[PRAAx] le (num 6*pw x (num 4)*f*(x*b)*S*E*A) main ⋏
      le main (num 30*z.lifts*z.rank*f*b*S*E*A) := by
  intro D z f b A E S main
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have gap := (TerminalRateDirection.at_level s x t B seed M L left srcF srcG large div hB mesh horizon).andE₂
  have guards := cofinal_weight_guards s x t B srcF srcG principal orig
  have fit := TerminalGainArchPlacePartition.cofinal s x t places srcF.andE₁ six
  have hu : Γ ⊢[PRAAx] le (length z.places) f := le_trans (le_add_left _ _) fit.andE₂
  exact .andI (TerminalRateMainAmount.lower s x t B D M L places srcF.andE₁ six gap.andE₁)
    (upper (length z.places) f b (offWeight x z.far b) A z.lifts z.rank S E (amount s x t B D M L)
      hu guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ gap.andE₂)

#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMainBounds
