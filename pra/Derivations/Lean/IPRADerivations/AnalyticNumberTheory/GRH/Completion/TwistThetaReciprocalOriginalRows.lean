import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPanel
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalLattice
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal

/-! The original low interval uses the same native Mellin evaluator
as the detector panel, on the original uniform right endpoint mesh.
Its exact finite reversal has the reciprocal interval's coarse tags. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEulerIntegrandName (powerData powerF subst_powerData)
open GaussianExponentialRealPart (squarePrecision subst_squarePrecision)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaLeftMellinFineCells (fineCell powerPrecision)
open TwistThetaLeftMellinPanel (panelBody panelData panel_cell_at subst_panelData)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (f : PTm 2) (N prime b V j p x z s w B : PTm n) : PTm n :=
  let input := powerData w B b V
  qmul (ap2 powerF (squarePrecision powerF s input) input) (thetaSum f N (succ prime) b V j p x z)

ipra_subst observation [subst_powerData, subst_squarePrecision, subst_thetaSum, subst_qmul, subst_ap2]

def unitSample (f : PTm 2) (N prime b V j p x z s w B : PTm n) : PTm n :=
  qmul (radiusPoint one V) (observation f N prime b V j p x z s w B)

ipra_subst unitSample [subst_radiusPoint, subst_observation, subst_qmul]

def originalBody (f : PTm 2) : PTm 2 := multiplyBody (panelBody f)

def originalData (N prime A V j p x z H T w B : PTm n) : PTm n :=
  pairT (radiusPoint one V) (panelData N prime (succ A) V one j p x z H T w B)

ipra_subst originalData [subst_panelData, subst_radiusPoint]

theorem original_at (f : PTm 2) (i N prime A V j p x z H T w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (originalBody f) i (originalData N prime A V j p x z H T w B) ≐
      unitSample f N prime (succ A+i) V j p x z (powerPrecision T H) w B := by
  let s := powerPrecision T H
  let a := succ A
  let d := panelData N prime a V one j p x z H T w B
  have read := (multiply_body_at (Γ := Γ) (panelBody f) (radiusPoint one V) i d).eqTrans
    (qmul_congr (.eqRefl _) (panel_cell_at f i N prime a V one j p x z H T w B))
  have time : Γ ⊢[PRAAx] a*one+i ≐ a+i := congrAdd (Common.mul_one_right a) (.eqRefl i)
  have value : Γ ⊢[PRAAx] observation f N prime (a*one+i) (V*one) j p x z s w B ≐
      observation f N prime (a+i) V j p x z s w B := by
    ipra_congr (observation f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with
      [.eqRefl _, .eqRefl _, time, Common.mul_one_right V, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
        .eqRefl _, .eqRefl _, .eqRefl _]
  exact read.eqTrans (qmul_congr (.eqRefl _) value)

/-- The reversed original fold still uses the literal ordinary
right-endpoint samples and aligns exactly with the reciprocal tags. -/
theorem reversed_original_at (f : PTm 2) (i N prime A V j p x z H T w B L : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] inst2 (reverseBody (originalBody f)) i
      (GaussianRationalFiniteSumReversal.data L (originalData N prime A V j p x z H T w B)) ≐
      unitSample f N prime (timeIndex A L i) V j p x z (powerPrecision T H) w B := by
  let d := originalData N prime A V j p x z H T w B
  let t := monus L (succ i)
  have rightEndpoint : Γ ⊢[PRAAx] succ A+t ≐ timeIndex A L i :=
    (succ_add A t).eqTrans ((add_succ A t).eqSymm.eqTrans
      (congrAdd (.eqRefl A) (Common.monus_succ_of_lt hi).eqSymm))
  have read : Γ ⊢[PRAAx] unitSample f N prime (succ A+t) V j p x z (powerPrecision T H) w B ≐
      unitSample f N prime (timeIndex A L i) V j p x z (powerPrecision T H) w B := by
    ipra_congr (unitSample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with
      [.eqRefl _, .eqRefl _, rightEndpoint, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
        .eqRefl _, .eqRefl _, .eqRefl _]
  exact (reverse_body_at (originalBody f) i L d).eqTrans
    ((original_at f t N prime A V j p x z H T w B).eqTrans read)

#print axioms original_at
#print axioms reversed_original_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalRows
