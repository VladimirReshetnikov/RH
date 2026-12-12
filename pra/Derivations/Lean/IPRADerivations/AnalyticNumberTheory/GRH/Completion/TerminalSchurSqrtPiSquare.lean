import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSqrtPiSnapshot
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtValues

/-! Squaring the native named positive square root of π recovers the
native π name at independently chosen later observations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurSqrtPiSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFastValueCut (exponent)
open GaussianGammaHalfSqrtValues (sqrtF sqrt_regular)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiplyModulus multiply_at)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_readback square_at_pi_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareF : PR 2 := multiplyF sqrtF sqrtF

def data (x : PTm n) := multiplyData sqrtF sqrtF x x

ipra_subst data [GaussianNameArithmetic.subst_multiplyData]

theorem square_at (p x : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 squareF p (data x)) (ap2 GaussianGammaHalfPiName.nameF p x) (num 7) (unit p) := by
  let k := exponent (multiplyModulus sqrtF sqrtF x x) p
  let A := rootNumerator k
  let B := rootDenominator k
  let T := unit p
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hT : Γ ⊢[PRAAx] le one T := unit_positive p
  let r := fraction A B
  have fixed : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qmul r r) ≐ qmul r r :=
    GaussianExponentialReference.recode_fixed _ (qmul_canonical r r)
  have read : Γ ⊢[PRAAx] ap2 squareF p (data x) ≐ fraction (A*A) (B*B) :=
    (multiply_at sqrtF sqrtF x x p).eqTrans
      ((GaussianNameArithmetic.recode_congr (qmul_congr (root_readback k x) (root_readback k x))).eqTrans
        (fixed.eqTrans
          (GaussianEulerDampedTimeRate.fraction_product A B A B hB hB)))
  have later : Γ ⊢[PRAAx] le T B := by
    unfold T B rootDenominator
    apply dyadic_monotone
    unfold k exponent GaussianGammaHalfSqrtPi.rootClock
    ipra_le!
  have enlarge : Γ ⊢[PRAAx] le ((num 6*T+B)*T) (num 7*(B*T)) := by
    ipra_le! with [mul_le_mul_right T later] using [T]
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hB hT) hT enlarge (square_at_pi_sample k p x))

theorem square_cross (x : PTm n) : Γ ⊢[PRAAx] crossEquivalent squareF GaussianGammaHalfPiName.nameF (data x) x := by
  have regular := sqrt_regular (Γ := Γ) x
  apply equivalent_of_envelope _ _ _ _ (num 7) (multiply_fast _ _ _ _ regular regular) (GaussianGammaHalfPiName.name_regular x)
  unfold rawDiagonal
  ipra_enter using [subst_data]
  exact square_at (var 0) (Syn.shift x)

#print axioms square_cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurSqrtPiSquare
