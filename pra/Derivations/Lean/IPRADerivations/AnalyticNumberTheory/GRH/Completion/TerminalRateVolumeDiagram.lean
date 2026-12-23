import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeBalance

/-! Transfer a short covolume estimate in terms of the three actual
diagram sums and branch cost to the jet test. The mesh comparison
leaves the same two units per selected column used in cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeDiagram

open_ipra
open TerminalRateProjectionAllowance (sourceAllowance)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (horizonDemand rowDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateDiagramLower (main)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateLevel (normalize)
open TerminalRateSchedule (price)

variable {Γ : List (Fm PTm 1)}

private theorem convert (d : ZT 1) (r K R O W E F f a A ℓ debit : PTm 1)
    (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] le (F*F*(R+E*O)) (F*F*W+E*f*a*pw A (num 3)))
    (tight : Γ ⊢[PRAAx] le (K*f*a*pw A (num 3)) (two*ℓ*(F*F*F)))
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat W-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ)))) := by
  apply zle_scale_cancel (Common.one_le_mul _ _ hF hF)
  ipra_zle 𝔞 (F*F)*zsl paid + 𝔞 (K*r)*sl rows + 𝔞 (E*r)*sl tight

/-- Include the class and projection factor before cancelling with the long volume. -/
theorem rounded_at_price (s : Inputs) (t B D demand N r : PTm 1) (d : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let z := data s x t B p
    let fee := price s x t B p D demand N
    let M := fee.mesh
    let L := fee.horizon
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let P := logNum M F p
    let debit := E*(x*z.base)*totalPlaceCount x*P
    let R := diagram s x t B D M L
    let O := branch x z.lifts f F P+sourceAllowance f (x*z.base) (logNum M F z.base)+F*(pw x (num 99)+two)
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (main s x t B D M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ))))) := by
  intro x p z fee M L K ℓ f E F P debit R O h
  let H := harmonicHorizon (atNear s x t)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  ipra_rcases sources as ⟨srcF,srcG⟩
  have cert := TerminalRateSelected.selected s x t B D srcF srcG large orig div bounds.andE₁ bounds.andE₂
  have win := cert.andE₂.andE₂.andE₂
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N srcF srcG places
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ demand) clock.andE₂.andE₂.andE₁
  have leL (U : PTm 1) (hU : Γ ⊢[PRAAx] le U (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*U) L :=
    le_trans (mul_le_mul_left M hU) clock.andE₂.andE₁
  have hPeriod := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hRow := leL (rowDemand (cofinalBase s x t)) (by ipra_le! using [horizonDemand])
  have hp := leL (pw (cofinalBase s x t) (num 25*nearRank x)) (by ipra_le! using [horizonDemand])
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hM)) (leL H (by ipra_le! using [H,horizonDemand]))
  have period := TerminalGainArchCofinalPeriod.at_level s x t B D M L srcF srcG principal orig hB hM
    bounds.andE₂ cert.andE₁ hH hPeriod
  have high := TerminalRateDiagramUpper.projected_with_rounding s x t B D M L srcF srcG six places hB hM win hRow hp period.andE₂.andE₂
  have cap := TerminalRateVolumeLog.tight s x t B p M L right srcF srcG places six hB hM win hp
  exact convert d r K R O (main s x t B D M L) E F f (x*z.base) (logNum M F z.base) ℓ debit
    (factorial_positive L) high cap.andE₁ h

private theorem extend (d : ZT 1) (K r E F R O X debit S : PTm 1)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*(O+F*X))-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*(O+S+F*(X+two)))-ZT.ofNat debit)) := by
  ipra_zle zsl h + 𝔞 (K*r*E*(S+two*F))

theorem projected_at_price (s : Inputs) (t B seed demand N r : PTm 1) (d : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let z := data s x t B p
    let fee := price s x t B p D demand N
    let M := fee.mesh
    let L := fee.horizon
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let P := logNum M F p
    let debit := E*(x*z.base)*totalPlaceCount x*P
    let R := diagram s x t B D M L
    let O := branch x z.lifts f F P+F*pw x (num 99)
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (main s x t B D M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ))))) := by
  intro x D p z fee M L K ℓ f E F P debit R O h
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact rounded_at_price s t B D demand N r d left right sources large div hB
    (TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places)
    (extend d K r E F R (branch x z.lifts f F P) (pw x (num 99)) debit
      (sourceAllowance f (x*z.base) (logNum M F z.base)) h)

private theorem without_projection (d : ZT 1) (K r E F R O debit X : PTm 1)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*(O+F*X))-ZT.ofNat debit)) := by
  ipra_zle zsl h + 𝔞 (K*r*E*F*X)

theorem at_price (s : Inputs) (t B seed demand N r : PTm 1) (d : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let z := data s x t B p
    let fee := price s x t B p D demand N
    let M := fee.mesh
    let L := fee.horizon
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let P := logNum M F p
    let debit := E*(x*z.base)*totalPlaceCount x*P
    let R := diagram s x t B D M L
    let O := branch x z.lifts f F P
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*d)
      (ZT.ofNat (K*r)*(ZT.ofNat (main s x t B D M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ))))) := by
  intro x D p z fee M L K ℓ f E F P debit R O h
  exact projected_at_price s t B seed demand N r d left right sources large div hB
    (without_projection d K r E F R O debit (pw x (num 99)) h)

#print axioms rounded_at_price
#print axioms projected_at_price
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeDiagram
