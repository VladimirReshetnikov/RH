import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualFourierPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussNonunitFrequency

/-! The zero-frequency row in the bilateral theta transform contributes
at most the finite nonunit Gauss bound, including its original Gaussian
weight at the central node. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualZeroFrequency

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedLine (one_of_gcd_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (multiply_distance_bound)
open MetricTactics (distance_zero_of_bounded)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open GeneratedExponentTables (count)
open RawExponentTableProgram (totientT)
open CharacterRootSeparation (separationPrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaGaussNonunitFrequency (nonunitBudget nonunit_frequency_bound)
open TwistThetaDualFourierPrefix (original_gaussian_real_unit)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual Gaussian sample at zero times the original finite
zero-frequency Fourier sum may be discarded with this explicit error. -/
theorem zero_frequency_error (Q target d c l V j p z s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] distanceBounded (qmul (gaussianWeight zero V j z p) (frequencySum q o d c l zero)) qzero
      (nonunitBudget q d) (unit s) := by
  intro q o
  let P := q*d
  let W := gaussianWeight zero V j z p
  have hP : Γ ⊢[PRAAx] le two P :=
    le_congr (one_mul two) (.eqRefl P) (Common.mul_le_mul (selected_induces Q target hQ ht).andE₁ hd.andE₁)
  have nonunit : Γ ⊢[PRAAx] neg (gcd zero P ≐ one) := by
    ipra_enter [h] with [hP]
    exact lt_irrefl one _ (le_congr (.eqRefl _) (one_of_gcd_zero h) hP)
  have small := nonunit_frequency_bound Q target d c l zero s hQ ht hd ho hcop nonunit hs hc
  exact distance_congr (.eqRefl _) (qmul_zero_right W) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound W _ _ _ _ (unit_positive s)
      (original_gaussian_real_unit zero V j z p hV hj).andE₂ (distance_zero_of_bounded (unit_positive s) small))

#print axioms zero_frequency_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualZeroFrequency
