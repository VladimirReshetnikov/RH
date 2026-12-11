import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaFactor
import IPRADerivations.Foundations.FiniteQueryDemand
import IPRADerivations.Core.OrderTactics

/-! A single compact interval and frozen Pi clock serve every literal
ordinary right-edge query of a fixed strip grid. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaGridDemand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open GaussianGammaIntegralCutoffs (etaDen height top)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryRightGammaFactor (compactIndex frozenPiClock)
open TwistThetaStripGrid (denominator imaginaryNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def vertexGammaNumerator (Y b row : PTm n) : PTm n :=
  TwistThetaOrdinaryRightGammaChart.gammaNumerator (denominator b) one (imaginaryNumerator Y b row)

private def vertexGammaDenominator (b : PTm n) : PTm n :=
  TwistThetaOrdinaryRightGammaChart.gammaDenominator (denominator b)

ipra_subst vertexGammaNumerator [TwistThetaOrdinaryRightGammaChart.gammaNumerator,
  TwistThetaOrdinaryRightGammaChart.stripA, TwistThetaOrdinaryRightGammaChart.stripD,
  TwistThetaOrdinaryRightGammaChart.stripB, TwistThetaGammaStripChart.numerator,
  TwistThetaGammaStripChart.realNumerator, TwistThetaStripGrid.denominator, imaginaryNumerator,
  ComplexLogarithmRemainder.subst_code, ZT.subst_ofNat, ZT.subst_sub, ZT.subst_mul]
ipra_subst vertexGammaDenominator [TwistThetaOrdinaryRightGammaChart.gammaDenominator,
  TwistThetaOrdinaryRightGammaChart.stripD, TwistThetaGammaStripChart.denominator, TwistThetaStripGrid.denominator]

private def compactAt (p Y b row : PTm n) : PTm n :=
  TwistThetaGammaFrozenCompact.tailIndex (TwistThetaFineGammaFactor.referencePrecision p)
    (vertexGammaNumerator Y b row) (radius Y) (vertexGammaDenominator b) (num 4)

ipra_subst compactAt [TwistThetaGammaFrozenCompact.tailIndex, TwistThetaGammaFrozenCompact.inverseCap,
  TwistThetaFineGammaFactor.referencePrecision, TwistThetaGammaStripChart.radius,
  GaussianFastValueCut.exponent, GaussianFastValueCut.normalizer, GaussianEulerCompactExhaustion.budget,
  GaussianNameBounds.subst_U, TwistThetaGammaPiScale.scaleData, TwistThetaGammaPiScale.negativeExpData,
  TwistThetaGammaPiScale.subst_exponentData, TwistThetaGammaPiScale.subst_exponentRadius,
  GaussianNameRingLaws.subst_negativeData, GaussianRootSchedule.subst_binaryLength]

private def compactData (p Y b : PTm n) : PTm n := pairT p (pairT Y b)

private def compactBody : PTm 2 :=
  let x := var 1
  compactAt (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0)

private theorem compact_at (p Y b row : PTm n) :
    Γ ⊢[PRAAx] inst2 compactBody row (compactData p Y b) ≐
      compactIndex p Y (denominator b) one (imaginaryNumerator Y b row) := by
  change Γ ⊢[PRAAx] inst2 compactBody row (compactData p Y b) ≐ compactAt p Y b row
  simp only [compactBody,inst2,subst_compactAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (compactAt (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [fst_pair p (pairT Y b), (congrFst (snd_pair p (pairT Y b))).eqTrans (fst_pair Y b),
      (congrSnd (snd_pair p (pairT Y b))).eqTrans (snd_pair Y b), .eqRefl row]
    using [compactData, subst_compactAt]

def compactCap (p Y b : PTm n) : PTm n :=
  finiteMaximum compactBody (succ (TwistThetaStripGrid.height Y b)) (compactData p Y b)

def lowerEndpointCap (p Y b : PTm n) : PTm n := timeDenominator (compactCap p Y b) (num 4) (radius Y)
def upperEndpointCap (p Y b : PTm n) : PTm n := top (compactCap p Y b) (num 4) (radius Y)

theorem endpoint_caps_at (p Y b row : PTm n) (inside : Γ ⊢[PRAAx] le row (TwistThetaStripGrid.height Y b)) :
    let a := compactIndex p Y (denominator b) one (imaginaryNumerator Y b row)
    Γ ⊢[PRAAx] le (timeDenominator a (num 4) (radius Y)) (lowerEndpointCap p Y b) ⋏
      le (top a (num 4) (radius Y)) (upperEndpointCap p Y b) := by
  intro a
  have cap := le_congr (compact_at p Y b row) (.eqRefl _)
    (finiteMaximum_at compactBody (x := compactData p Y b) (Order.lt_succ_of_le inside))
  have hHeight : Γ ⊢[PRAAx] le (height a (num 4) (radius Y)) (height (compactCap p Y b) (num 4) (radius Y)) :=
    add_le_add_right (num 10) (add_le_add_right _ (add_le_add_right (num 4) cap))
  exact .andI (mul_le_mul_left _ (GaussianExponentialReference.unit_monotone (mul_le_mul_left (num 4) hHeight)))
    (mul_le_mul_left two hHeight)

private theorem frozen_scale_clock (p R w : PTm n) :
    TwistThetaGammaFrozenPiScale.frozenClock p R w =
      GaussianFastValueCut.exponent R (GaussianFastValueCut.exponent
        (GaussianRadiusExponentialLipschitzRate.factor (GaussianNamedRadiusExponentialFreeze.radius
          (GaussianNameRingLaws.negativeF TwistThetaGammaPiScale.exponentF)
          (GaussianNameRingLaws.negativeData (TwistThetaGammaPiScale.exponentData R w)))) p) := rfl

private def clockAt (p Y b E T z row : PTm n) : PTm n :=
  TwistThetaFineGammaFactor.piClock p (radius Y) E T (vertexGammaNumerator Y b row) (radius Y)
    (vertexGammaDenominator b) (num 4) z

ipra_subst clockAt [TwistThetaFineGammaFactor.piClock, TwistThetaGammaStripChart.radius,
  TwistThetaGammaFrozenCompact.freezeClock, TwistThetaGammaFrozenKernel.frozenClock, frozen_scale_clock,
  TwistThetaFineGammaFactor.referencePrecision, TwistThetaFineGammaFactor.rowClock,
  TwistThetaFrozenKernelUniformRows.rowError, TwistThetaGaussianFrozenDecay.frozenClock,
  GaussianFastValueCut.exponent, GaussianFastValueCut.normalizer, GaussianEulerCompactPowerMajorant.majorant,
  GaussianEulerCompactPowerMajorant.exponentRadius, GaussianNameBounds.subst_U,
  GaussianGammaReciprocalInverse.gammaData, GaussianGammaReciprocalInverse.gammaHeight]

private def clockData (p Y b E T z : PTm n) : PTm n :=
  pairT (compactData p Y b) (pairT (pairT E T) z)

private def clockBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let et := fstT y
  clockAt (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT et) (sndT et) (sndT y) (var 0)

private theorem clock_at (p Y b E T z row : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody row (clockData p Y b E T z) ≐
      frozenPiClock p Y (denominator b) one E T z (imaginaryNumerator Y b row) := by
  let x := clockData p Y b E T z
  let u := compactData p Y b
  let v := pairT (pairT E T) z
  have left : Γ ⊢[PRAAx] fstT x ≐ u := fst_pair u v
  have right : Γ ⊢[PRAAx] sndT x ≐ v := snd_pair u v
  have py := (congrSnd left).eqTrans (snd_pair p (pairT Y b))
  have et := (congrFst right).eqTrans (fst_pair (pairT E T) z)
  change Γ ⊢[PRAAx] inst2 clockBody row x ≐ clockAt p Y b E T z row
  simp only [clockBody,inst2,subst_clockAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (clockAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
    [(congrFst left).eqTrans (fst_pair p (pairT Y b)),
      (congrFst py).eqTrans (fst_pair Y b), (congrSnd py).eqTrans (snd_pair Y b),
      (congrFst et).eqTrans (fst_pair E T), (congrSnd et).eqTrans (snd_pair E T),
      (congrSnd right).eqTrans (snd_pair (pairT E T) z), .eqRefl row] using [subst_clockAt]

/-- This maximum is taken after the shared endpoint choices, so every right
vertex uses exactly one fixed Pi observation for both its native factors. -/
def frozenClockCap (p Y b E T z : PTm n) : PTm n :=
  finiteMaximum clockBody (succ (TwistThetaStripGrid.height Y b)) (clockData p Y b E T z)

theorem frozen_clock_cap_at (p Y b E T z row : PTm n)
    (inside : Γ ⊢[PRAAx] le row (TwistThetaStripGrid.height Y b)) :
    Γ ⊢[PRAAx] le (frozenPiClock p Y (denominator b) one E T z (imaginaryNumerator Y b row))
      (frozenClockCap p Y b E T z) :=
  le_congr (clock_at p Y b E T z row) (.eqRefl _)
    (finiteMaximum_at clockBody (x := clockData p Y b E T z) (Order.lt_succ_of_le inside))

#print axioms frozen_clock_cap_at
#print axioms endpoint_caps_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaGridDemand
