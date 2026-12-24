import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchPeriod

/-! The original center and principal level define the normalized
jet period numerator at the actual cofinal observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinalPeriod

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piPrecision cofinal_width_reserve)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchCompensation (scaled_log)
open TerminalGainArchPeriod (period scaled_lower paid)
open private floors from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)

variable {Γ : List (Fm PTm 1)}

theorem at_level (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (primes : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (horizon :
      let b := cofinalBase s x t
      let k := piPrecision s x
      let E := levelPower (fullCount s.leftModulus x)
      let T := FinalLevelPiBracket.denominator k
      Γ ⊢[PRAAx] le (M*(b+b*T+pw b (num 20)+pw b (num 22)+pw b E)) L) :
    let b := cofinalBase s x t
    let k := piPrecision s x
    let E := levelPower (fullCount s.leftModulus x)
    let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
    let F := fact L
    let A := logNum M F b
    let P := FinalLevelPiBracket.numerator k
    let T := FinalLevelPiBracket.denominator k
    let C := E*(logNum M F I+logNum M F T)+logNum M F D
    let G := E*logNum M F P
    let config := atNear s x t
    let f := originalSource config config.rightModulus
    let H := harmonicHorizon config
    let cp := centreAt H L (scalarAt f.centerPos (var 0))
    let cn := centreAt H L (scalarAt f.centerNeg (var 0))
    let V := period E F cp cn C G
    Γ ⊢[PRAAx] (E*cn+G+V ≐ E*(F+cp)+C) ⋏
      le (num 17*E*A) V ⋏ le (two*E*A+V+num 4*E*quo F M) (num 30*E*A) := by
  intro b k E I F A P T C G config f H cp cn V
  let W := windowWidth s x t
  let Q := progressionModulus s.leftModulus s.twist x
  let g := fullCount s.leftModulus x
  let m := nearRank x
  have place : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have fit := floors b (b*T) (pw b (num 20)) (pw b (num 22)) (pw b E) M L horizon
  have lowerN := cofinal_cutoff_bounds s x t srcF srcG place
  have lowerB := cofinal_width_reserve s x t srcF srcG place
  have Wwide : Γ ⊢[PRAAx] le (num 34) W :=
    le_trans (show Γ ⊢[PRAAx] le (num 34) (num 62501) by ipra_le!)
      (le_trans lowerN.andE₁ (le_base_pw Common.one_le_two))
  have width : Γ ⊢[PRAAx] le (num 34) (pw (W+two) two) :=
    le_trans Wwide (le_trans (le_add_right _ _) (le_base_pw Common.one_le_two))
  have bWide := le_trans (pw_le_pw_exp Common.one_le_two width) lowerB
  have logs := log_lower M F b hM bWide (le_trans fit.andE₁
    (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have bEight : Γ ⊢[PRAAx] le (num 8) b :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (show Γ ⊢[PRAAx] le (num 3) (num 34) by ipra_le!))) bWide
  have bd := cofinal_weight_guards s x t B srcF srcG large orig
  have hb := le_trans bd.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ bd.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Γ) (scaledExponent m g))
  have piLo : Γ ⊢[PRAAx] le T P :=
    le_trans (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)) pi.andE₂.andE₁
  have piHi := le_trans pi.andE₂.andE₂ (mul_le_mul_right T bEight)
  have main := principal_product_bounds s.twist Q b W primes
  have low := scaled_lower b I D P T E M L hM hb pi.andE₁ main.andE₁ piHi
    fit.andE₂.andE₂.andE₁ fit.andE₂.andE₁ (le_trans (show Γ ⊢[PRAAx] le F (num 16*F) by ipra_le!) logs)
  have high := scaled_log b I D P T E M L hM hb main.andE₂
    (le_trans Dhi (pw_le_pw E bd.andE₂.andE₂.andE₁)) (le_trans pi.andE₁ piLo) piLo
    fit.andE₂.andE₂.andE₂.andE₁ fit.andE₂.andE₂.andE₂.andE₂
  have centre := TerminalGainArchCentre.cofinal s x t B one M L srcF srcG place hB hM fit.andE₁ later
  have unitPaid : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM))
      (Division.mul_quo_le (Common.pos_of_one_le hM))
  exact paid E F cp cn C G A (quo F M) logs centre unitPaid low high

#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinalPeriod
