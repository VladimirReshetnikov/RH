import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalMarkedMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaQuadratureFirstMoment

/-! The original marked candidate fold at each uniform-grid node has the
explicit first-moment radius of its dyadic quadrature shell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalFirstMomentAtNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalLE transitive)
open RationalConvexSecants (multiply_natural_representation scale)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open TwistChoiceSelection (markedCount parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDyadicQuadrature (shellStart)
open TwistThetaMarkedEnvelope (lowerBody sampleData envelope_rows)
open TwistThetaMarkedFirstMoment (envelopeBound firstMoment marked_count_le)
open TwistThetaMomentBudget (totalCost)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalMarkedMoments (momentRadius original_marked_first_moment_le)
open TwistThetaOriginalSecondMoment (momentNumerator)
open TwistThetaQuadratureFirstMoment (at_shell_node firstCost)
open TwistThetaTimeEnvelope (lateTimeNumerator lateTimeDenominator)

/-- Pointwise input to detector quadrature for the literal marked
first moment. The square observation uses clock 2*d, so its dyadic
allowance after extracting the root is exactly 3/2^d. -/
theorem original_first_moment_at_node {n : ℕ} {Γ : List (Fm PTm n)}
    (f detector envelope : PTm 2)
    (N d K k g W i j coefficientPrecision amplitudeData piData reciprocalPrecision
      modulus residue detectorData envelopeData : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i))
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData)
    (positive : Γ ⊢[PRAAx] nonnegativeRows envelope (pw W k*pw W k) envelopeData)
    (domination : let T := pw W k
      let U := K+i
      let V := T*K
      Γ ⊢[PRAAx] envelopeBound (originalBody f) detector envelope N (T*T) U V
        (originalData U V j coefficientPrecision amplitudeData piData)
        (parameters modulus residue detectorData) envelopeData) :
    let T := pw W k
    let E := pw two g
    let P := unit d
    Γ ⊢[PRAAx] rationalLE (firstMoment detector envelope (T*T)
      (parameters modulus residue detectorData) envelopeData)
      (fraction (firstCost k*(T*T)*(W*P+num 3*E)) (E*P)) := by
  intro T E P
  let U := K+i
  let V := T*K
  let p := two*d
  let M := lateTimeNumerator p k U V
  let H := lateTimeDenominator p k U V
  let y := parameters modulus residue detectorData
  let C := markedCount detector (T*T) y
  let R := momentNumerator T k U V p
  let A := T*T*(T*T)*totalCost k*M
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul T K (pw_one_le hW k) hK
  have hScale : Γ ⊢[PRAAx] le V (T*U) := mul_le_mul_left T (le_add_right K i)
  have hH : Γ ⊢[PRAAx] le one H :=
    positive_product _ (unit p) (RationalArgmin.denominator_positive _) (unit_positive p)
  have square := original_marked_first_moment_le f detector envelope N T U V j coefficientPrecision
    amplitudeData piData k p reciprocalPrecision modulus residue detectorData envelopeData
    hk hN hV hScale hj coef positive domination
  have count : Γ ⊢[PRAAx] le C (T*T) := marked_count_le detector (T*T) modulus residue detectorData
  have rep := multiply_natural_representation C (momentRadius T k U V p) R H (fraction_represents R H hH)
  have clear : Γ ⊢[PRAAx] le (H*(C*R)) (A*H) :=
    le_congr (by ipra_ring) (by dsimp only [A, R, M, momentNumerator]; ipra_ring)
      (mul_le_mul_left (R*H) count)
  have widened : Γ ⊢[PRAAx] rationalLE (scale C (momentRadius T k U V p)) (fraction A H) :=
    comparison_of_cleared _ _ _ _ _ _ hH hH rep (fraction_represents A H hH) clear
  exact at_shell_node _ d K k g W i hK hW hk inShell (transitive square widened)

/-- The computed lower square-root rows satisfy the pointwise first-moment bound. -/
theorem sampled_first_moment_at_node {n : ℕ} {Γ : List (Fm PTm n)}
    (f detector : PTm 2)
    (N d K k g W i j coefficientPrecision amplitudeData piData reciprocalPrecision
      modulus residue detectorData sqrtScale : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one) (hS : Γ ⊢[PRAAx] le one sqrtScale)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i))
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData) :
    let T := pw W k
    let U := K+i
    let V := T*K
    let E := pw two g
    let P := unit d
    let x := originalData U V j coefficientPrecision amplitudeData piData
    Γ ⊢[PRAAx] rationalLE (firstMoment detector (lowerBody (originalBody f)) (T*T)
      (parameters modulus residue detectorData) (sampleData N U V x sqrtScale))
      (fraction (firstCost k*(T*T)*(W*P+num 3*E)) (E*P)) := by
  intro T U V E P x
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul T K (pw_one_le hW k) hK
  have rows := envelope_rows (originalBody f) detector N (T*T) U V x
    (parameters modulus residue detectorData) sqrtScale hV hS
  exact original_first_moment_at_node f detector _ N d K k g W i j coefficientPrecision amplitudeData
    piData reciprocalPrecision modulus residue detectorData _ hN hK hW hk hj inShell coef rows.andE₁ rows.andE₂

#print axioms original_first_moment_at_node
#print axioms sampled_first_moment_at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalFirstMomentAtNode
