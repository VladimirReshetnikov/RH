import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPowerEndpoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainPrimitive
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The original finite power primitive approximates the negative
inverse of its exponent once both literal grid endpoints are paid. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianEulerVerticalExponentReference (source)
open GaussianEulerVerticalNativeProjection (argument)
open GaussianFastValueCut (distance_difference_same)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderMellinDecayBenchmark (reference)
open PrimeRemainderMellinPowerSum (primitiveDiff)
open RationalArgmin (rationalLE)
open RHContourMellinLowerEndpoint (power_at_equal)
open RHContourMellinPowerEndpoints (power_at_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem primitive_at_cutoff (p z R B T b N M m : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (ends : Γ ⊢[PRAAx] b+N ≐ b*T)
    (src : Γ ⊢[PRAAx] source (shifted z B) R B (b*T) b)
    (gap : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument (shifted z B)) B))
      (fstT (coefficient (reference one) one)))
    (coef : Γ ⊢[PRAAx] bounded (coefficient (shifted z B) B) M one)
    (inv : Γ ⊢[PRAAx] bounded (inverse z B) one one)
    (fine : Γ ⊢[PRAAx] le (unit m) T) (late : Γ ⊢[PRAAx] le T (unit p))
    (lowClock : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (primitiveDiff p z B b b N) (qnegative (inverse z B))
      (num 4+num 5) (unit m) := by
  let Y := shifted z B
  let I := inverse z B
  let L := point p Y B b b
  let U := point p Y B (b+N) b
  have hV := unit_positive (Γ := Γ) m
  have read : Γ ⊢[PRAAx] U ≐ point p Y B (b*T) b := by
    dsimp only [U]
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl p,.eqRefl Y,.eqRefl B,ends,.eqRefl b] using [point]
  have top := (distance_zero_iff _ _ T hT).iffMpr (power_at_cutoff p Y R B T b hT hR src gap late)
  have top' := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hV fine top)
  have low := power_at_equal p Y B b M m src.andE₁.andE₁ src.andE₂.andE₂ coef lowClock
  have endsNear := distance_difference_same U L qzero qone (num 4) (num 5) (unit m) hV top' low
  have negative : Γ ⊢[PRAAx] qmul I (qsub qzero qone) ≐ qnegative I := by
    ipra_gauss_eq
  exact distance_congr (.eqRefl _) negative (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound I _ _ _ (unit m) hV inv endsNear)

#print axioms primitive_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainEndpoint
