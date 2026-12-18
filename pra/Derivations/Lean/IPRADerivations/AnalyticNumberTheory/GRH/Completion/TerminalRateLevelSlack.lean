import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicLogFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassLedger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUpperReadback

/-! # An upper bound on the slack of level compensation

Reading the upper window on the same harmonic mesh cancels the large
period terms. The lower bound for the logarithm of the factorial costs
nothing. This leaves the linear logarithm allowance and four units for
the power and product estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevelSlack

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (cofinal_width_reserve integralNumerator piPrecision)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinalBase windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchActualPrice (meshFloor horizonDemand levelDemand periodDemand)
open TerminalGainArchCofinal (chosen_window level)
open TerminalGainCofinalSource (data)
open TerminalRateClassChange (slack levelSlack)
open TerminalRateDirection (periodAt)
open private I from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchActualPrice

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bound (f m a Y W cp cn A P F V C G J : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (period : Γ ⊢[PRAAx] (two*f)*cn+G+V ≐ two*f*(F+cp)+C)
    (jet : Γ ⊢[PRAAx] le (a*Y) (J+a*F))
    (placement : Γ ⊢[PRAAx] le (two*f*P+m*G) (two*m*W+m*C+num 4*F)) :
    let E := two*f
    let H := E*J+a*V
    Γ ⊢[PRAAx] le (slack f m a E Y W cp cn A P H) (f*E*a*(num 4*F+num 32*A)) := by
  intro E H
  apply Order.monus_le_of_le_add
  have err := mul_le_mul_left (f*a*num 4*F) (Common.one_le_mul _ _ Common.one_le_two hf)
  have eq := congrMul (Prf.eqRefl (Γ := Γ) (f*m*a)) period
  ipra_le! with [err,eq,mul_le_mul_left (f*E*m) jet,mul_le_mul_left (f*a) placement] using [E,H]

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B D M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Δ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Δ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Δ ⊢[PRAAx] le one B)
    (bounds : Δ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Δ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Δ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let z := data s x t B p
    let b := z.base
    let a := x*b
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    Δ ⊢[PRAAx] le (levelSlack s x t B D M L) (f*E*a*(num 4*F+num 32*logNum M F b)) := by
  intro p z b a f E F
  let m := nearRank x
  let K := scaledExponent m f
  let k := piPrecision s x
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  let U := integralNumerator s x t D T
  let Q := progressionModulus s.leftModulus s.twist x
  let R := windowWidth s x t
  let u := length z.places
  let w := offWeight x z.far b
  let W := meanNumerator u f M F x z.far b
  let cfg := atNear s x t
  let J := harmonicHorizon cfg
  let src := originalSource cfg cfg.rightModulus
  let cp := centreAt J L (scalarAt src.centerPos (var 0))
  let cn := centreAt J L (scalarAt src.centerNeg (var 0))
  let C := E*(logNum M F (I s x t)+logNum M F T)+logNum M F D
  let G := E*logNum M F P
  have principal : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Δ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have cert := TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂
  have win := chosen_window s x t D sources.andE₁ sources.andE₂ principal orig bounds.andE₁ bounds.andE₂
    cert.andE₁ cert.andE₂.andE₁
  have hp := le_trans Common.one_le_two (prime_of_test win.andE₁.andE₁).andE₁
  ipra_rcases cofinal_weight_guards s x t B sources.andE₁ sources.andE₂ principal orig as
    ⟨hm,hf,_,_,hu,hw,small⟩
  have hb := le_trans hw small
  have hx := (TerminalGainArchRowReserve.geometry s x t B p sources.andE₁ sources.andE₂ places hB).andE₁
  have ha := Common.one_le_mul x b (le_trans (Common.one_le_succ (num 3)) hx) hb
  have clock : Δ ⊢[PRAAx] le (K+E+two) M :=
    le_trans (by ipra_le! using [meshFloor,K,E,m,f]) mesh
  have hM := le_trans Common.one_le_two (le_trans (le_add_left _ _) clock)
  have leL (v : PTm 1) (h : Δ ⊢[PRAAx] le v (horizonDemand s x t D)) : Δ ⊢[PRAAx] le (M*v) L :=
    le_trans (mul_le_mul_left M h) horizon
  have hP := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hJ : Δ ⊢[PRAAx] le J L := le_trans
    (le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hM)) (leL J (by ipra_le! using [J,cfg,horizonDemand]))
  have hA := leL (fact (x*cofinalBase s x t)) (by ipra_le! using [horizonDemand,levelDemand])
  have hIT := leL (I s x t*T) (by ipra_le! using [horizonDemand,levelDemand,T,k])
  have hU := leL U (by ipra_le! using [horizonDemand,levelDemand,U,T,k])
  have period := TerminalGainArchCofinalPeriod.at_level s x t B D M L sources.andE₁ sources.andE₂
    principal orig hB hM bounds.andE₂ cert.andE₁ hJ hP
  have wide := cofinal_width_reserve s x t sources.andE₁ sources.andE₂ places
  have width : Δ ⊢[PRAAx] le (pw two (succ R)) b :=
    le_trans (pw_le_pw_exp Common.one_le_two (le_trans (by ipra_le!) (le_base_pw Common.one_le_two))) wide
  have eight : Δ ⊢[PRAAx] le (num 8) b :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (by ipra_le! with [Common.pw_two (Γ := Δ) (R+two)]))) wide
  have hI := le_trans (le_base_pw (Common.one_le_succ (num 19)))
    (principal_product_bounds s.twist Q b R cert.andE₁).andE₁
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Δ) K)
  have hlo := le_trans (Common.one_le_mul _ _ Common.one_le_two pi.andE₁) pi.andE₂.andE₁
  have hhi := le_trans pi.andE₂.andE₂ (mul_le_mul_right T (le_trans eight hI))
  have row := TerminalRateUpperReadback.upper m f u b w (I s x t) D P T p (pw two (succ R)) M L
    (le_trans Common.one_le_two hm) hf hu hb hw (le_trans hb hI) bounds.andE₁ hlo pi.andE₁ hp
    hhi width clock hIT hU win.andE₂.andE₂.andE₂
  exact bound f m a (logNum M F a) W cp cn (logNum M F b) (logNum M F p) F (periodAt s x t D M L)
    C G (logNum M F (fact a)) hf period.andE₁ (HarmonicLogFactorial.lower a M L ha hM hA) row

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevelSlack
