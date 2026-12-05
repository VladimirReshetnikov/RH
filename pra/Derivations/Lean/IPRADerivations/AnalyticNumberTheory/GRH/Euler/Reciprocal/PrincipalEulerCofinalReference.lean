import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalEulerRateReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPrefixRetiming

/-! On Re(s)≥1+1/R one may choose a later Euler cutoff and both its sampling
clocks independently of the original report's resolution. Its corrected
principal floor has denominator 2R(32+64R). The same late clocks pay the
cofinal comparison back to the original prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalReference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalLowerBounds (lower)
open GaussianRationalHorner (positive_product)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RawCharacterDyadicRate (gap)
open RawCharacterRealWeightAgreement (rawClock)
open PrincipalRegularizedCofinalTail (cutoff commonPhaseClock)
open PrincipalEulerHeadFloor (denominatorLinear head_floor_linear)
open RawCharacterPrunedSampling (inputPrecision)
open RetainedMobiusCutoffInverse (rootClock pays_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tailStage (R : PTm n) : PTm n := binaryLength (num 4*(R*denominatorLinear R))

def steps (R : PTm n) : PTm n := (PrincipalEulerReportBudget.stage R+tailStage R)*R

def length (q τ R : PTm n) : PTm n := cutoff q two (τ+steps R)

def phase (q τ R old a b tp tn B : PTm n) : PTm n :=
  (old+commonPhaseClock q τ (steps R) a b tp tn b B two)+
    (PrincipalMobiusCutoffInverse.precision (length q τ R) (num 8)+num 7)

def weight (q τ R K p a b tp tn : PTm n) : PTm n :=
  rootClock (length q τ R) (K+rawClock p b) p a b tp tn b

theorem denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (denominatorLinear R) := by
  have h : Γ ⊢[PRAAx] le one (GaussianDyadicPrefixBounds.capLinear two R) :=
    le_trans Common.one_le_two (le_add_right _ _)
  exact positive_product _ _ (Common.one_le_succ _) (positive_product _ _ (Common.one_le_succ _) h)

theorem late_floor (q J τ R oldK oldP a b tp tn B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) :
    let X := length q τ R
    let p := phase q τ R oldP a b tp tn B
    let K := weight q τ R oldK p a b tp tn
    let z := centeredQuery J a b tp tn b
    Γ ⊢[PRAAx] lower (rawCorrected X q K p a b tp tn b (anchor J) z) one (two*(R*denominatorLinear R)) := by
  intro X p K z
  let D := denominatorLinear R
  let g := PrincipalEulerReportBudget.stage R
  let t := tailStage R
  let u := steps R
  let P := PrincipalMobiusCutoffInverse.precision X (num 8)
  let f := oldP+commonPhaseClock q τ u a b tp tn b B two
  have p7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ P) (le_add_left _ f)
  have pp : Γ ⊢[PRAAx] le P p := le_trans (le_add_right _ _) (le_add_left _ f)
  have u0 : Γ ⊢[PRAAx] le u (two*(τ+u)) := by ipra_le 2*sl (zero_le τ)+sl (zero_le u)
  have big : Γ ⊢[PRAAx] le (unit u) X := le_trans (unit_monotone u0)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*(τ+u))) hq))
  have gstep : Γ ⊢[PRAAx] le (g*R) u := mul_le_mul_right R (le_add_right _ _)
  have tstep : Γ ⊢[PRAAx] le (t*R) u := mul_le_mul_right R (le_add_left _ _)
  have span := le_trans (PrincipalEulerReportBudget.rectangle (Γ := Γ) R) (le_trans (unit_monotone gstep) big)
  have val := head_floor_linear q X (oldK+rawClock p b) p a b tp tn b R hq (le_trans (unit_positive u) big)
    hb hb hr hg p7 pp span
  exact PrincipalDyadicPoleCorrection.corrected_of_head X q J K p a b tp tn R t D hq p7 hb hr hg
    (le_trans (unit_monotone tstep) big) (denominator_positive R) (binary_length_correct _).andE₁ val

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalReference
