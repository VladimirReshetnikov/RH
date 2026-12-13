import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRadialFactor
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierDriftFactorization
import IPRADerivations.Core.AlgebraTactics

/-! Read the two literal holomorphic derivative rows at the real
half-period into one radial Gaussian with a common damping offset.
The signed frequency in the original derivative evaluator is ±(2j+1). -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_neg zabs_ofNat)
open GaussianEulerDecayMesh (observation subst_observation observation_rescale)
open GaussianRationalHorner (qmul)
open GaussianFourierPhasePoint (point)
open GaussianFourierDriftFactorization (point_scale)
open GaussianPositiveRationalLogarithm (fraction)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiDerivativeRows (derivativeSample)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare radialCorrection holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (denominator rotation holomorphicSample)
open TerminalVacuumJacobiHorizontalSlope (slope)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiNativeSlope (slope_read)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex wave)
open TerminalVacuumSignedPhaseAdd (remainder_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

private theorem centre_zero : Γ ⊢[PRAAx] ZT.eq (quotient Z0 (two : PTm n)) Z0 := by
  have balance := (euclidean Z0 two (Common.one_le_two (Γ := Γ))).andE₁
  have digit := (remainder_nat two zero (Common.one_le_two (Γ := Γ))).eqTrans (rem_zero two)
  apply integer_cancel two _ _ Common.one_le_two
  ipra_lc -ZT.toZ_eq balance-natEq digit

theorem frequency (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back two Z0 j)) (signed back (odd j)) := by
  apply ZT.derive
  have h := ZT.toZ_eq (centre_zero (Γ := Γ))
  cases back <;>
    simp only [halfIndex,mode,stepIndex,signed,odd,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_neg,h] <;>
    ipra_simps <;> ring

private theorem wave_size (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] zabs (wave two Z0 (mode back two Z0 j)) ≐ two*odd j := by
  have size : Γ ⊢[PRAAx] ZT.eq (wave two Z0 (mode back two Z0 j)) (signed back (two*odd j)) := by
    apply ZT.derive
    have h := ZT.toZ_eq (frequency (Γ := Γ) back j)
    cases back <;>
      simp only [wave,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,h,signed,
        Bool.false_eq_true,if_false,if_true,ZT.toZ_neg] <;> ipra_simps <;> ring
  have read := zabs_congr (ZT.toZ_eq size)
  cases back
  · exact read.eqTrans (zabs_ofNat _)
  · exact read.eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))

/-- Both signed literal damped Gaussian values at a fixed frequency
have the same undivided rational time and the same damping offset. -/
theorem radial_at (back : Bool) (q c e H j : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] observation (c*radialSquare two H Z0 (mode back two Z0 j)) (denominator two e) q ≐
      observation (c*(H*H)+time c j) (timeDenominator e) q := by
  let A := c*(H*H)+time c j
  let D := timeDenominator e
  let w := zabs (wave two Z0 (mode back two Z0 j))
  have abs := wave_size (Γ := Γ) back j
  have zeroAbs := zabs_ofNat (Γ := Γ) (zero : PTm n)
  have cut : Γ ⊢[PRAAx] radialCorrection H Z0 ≐ num 4*(H*H) := by
    unfold radialCorrection
    have r : Γ ⊢[PRAAx] zabs (Z0 : ZT n)*zabs Z0 ≐ zero :=
      (congrMul zeroAbs zeroAbs).eqTrans (zero_mul _)
    exact congrMul (.eqRefl _) ((congrMonus (.eqRefl _) r).eqTrans (monus_zero _))
  have nume : Γ ⊢[PRAAx] c*radialSquare two H Z0 (mode back two Z0 j) ≐ A*num 4 := by
    unfold radialSquare
    exact (congrMul (.eqRefl c) (congrAdd (congrMul abs abs) cut)).eqTrans
      (by unfold A time; ipra_ring)
  have den : Γ ⊢[PRAAx] denominator two e ≐ D*num 4 := by unfold denominator D timeDenominator; ipra_ring
  have read : Γ ⊢[PRAAx] observation (c*radialSquare two H Z0 (mode back two Z0 j)) (denominator two e) q ≐
      observation (A*num 4) (D*num 4) q := by
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
      with [nume,den,.eqRefl q] using [subst_observation]
  exact read.eqTrans (observation_rescale A D (num 4) q
    (TerminalVacuumJacobiOriginSchedule.denominator_positive e he) (by ipra_le!))

/-- Absolute frequency and Gaussian factorization read the actual
finite derivative term at the original half-period. -/
theorem sample_at (back : Bool) (p q c e H h j : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    let i := mode back two Z0 j
    Γ ⊢[PRAAx] derivativeSample p q two c e H h Z1 Z0 i ≐
      qmul (qmul (observation (c*(H*H)+time c j) (timeDenominator e) q)
        (rotation p two (holomorphicIndex two Z1 Z0 i))) (slope back h (odd j)) := by
  intro i
  exact qmul_congr (qmul_congr (radial_at back q c e H j he) (.eqRefl _))
    (slope_read back h (odd j) _ (frequency back j))

/-- The pi sample in the original derivative is one common real
factor even for the two signed branches. -/
theorem slope_scaled (back : Bool) (h j : PTm n) :
    Γ ⊢[PRAAx] slope back h (odd j) ≐
      qmul (point back (odd j) one) (fraction (piNumerator h) (piDenominator h)) := by
  have denominatorEq : Γ ⊢[PRAAx] point back (odd j*piNumerator h) (one*piDenominator h) ≐ slope back h (odd j) := by
    unfold TerminalVacuumJacobiHorizontalSlope.slope
    ipra_congr (point back (var 0) (var 1) : PTm 2)
      with [.eqRefl _,one_mul _] using [point]
  exact ((point_scale back (odd j) one (piNumerator h) (piDenominator h) (le_refl one)
    (pi_guard h).andE₁).eqTrans denominatorEq).eqSymm

#print axioms slope_scaled
#print axioms frequency
#print axioms radial_at
#print axioms sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeRows
