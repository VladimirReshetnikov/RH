import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinMajorant
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCells
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Core.BinderTactics

/-! Once the native Poisson comparison supplies a paid squared norm
after time rescaling, the original low Mellin cell is dominated by the
reflected detector row with its exact reciprocal mesh weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalCellDominance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalReciprocalCells (imageWidth)
open GaussianRationalSumMajorant (majorized fraction_majorized majorized_multiply majorized_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply multiply_guard)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaLeftMellinMajorant (majorized_of_squared_bound)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying the original critical-line cell by P times time squared
compensates the width of the reciprocal interval at conductor P. -/
def timeScale (P V b : PTm n) : PTm n := radiusPoint (P*(b*b)) (V*V)

def reflectedWidth (P V a b : PTm n) : PTm n := fraction (V*monus b a) (P*(a*b))

/-- The existing reciprocal lattice is kept in the unscaled coordinate.
Its integral receives the reciprocal conductor factor outside the fold. -/
theorem width_rescale (P V a b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (fraction one P) (imageWidth V a b) ≐ reflectedWidth P V a b :=
  (fraction_multiply one P (V*monus b a) (a*b) hP (positive_product a b ha hb)).eqTrans
    (fraction_congr (one_mul _) (.eqRefl _))

private theorem weight_readback (P V a b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint a b) (radiusPoint (V*monus b a) (P*(a*b)))) (timeScale P V b) ≐
      radiusPoint (monus b a) V := by
  let d := monus b a
  let scale := (P*(a*(b*b)))*V
  have hb := le_trans ha hab
  have hPAB : Γ ⊢[PRAAx] le one (P*(a*b)) := by ipra_pos with [hP, ha, hb]
  have hVV := positive_product V V hV hV
  have hScale : Γ ⊢[PRAAx] le one scale := by ipra_pos with [hP, ha, hb, hV] using [scale]
  have pair := radius_multiply a b (V*d) (P*(a*b)) hb hPAB
  have both := radius_multiply (a*(V*d)) (b*(P*(a*b))) (P*(b*b)) (V*V)
    (positive_product _ _ hb hPAB) hVV
  have normalize : Γ ⊢[PRAAx] radiusPoint ((a*(V*d))*(P*(b*b))) ((b*(P*(a*b)))*(V*V)) ≐
      radiusPoint (d*scale) (V*scale) :=
    radius_congr (by dsimp only [scale]; ipra_ring) (by dsimp only [scale]; ipra_ring)
  exact (qmul_congr pair (.eqRefl _)).eqTrans (both.eqTrans (normalize.eqTrans (radius_rescale d V scale hV hScale)))

/-- At the right endpoint of the original cell, its time step times the
unscaled Mellin observation is dominated by the reflected width times
the majorant of the observation rescaled at raw conductor time. -/
theorem reciprocal_cell_majorized (q upper P V a b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (reflected : Γ ⊢[PRAAx] majorized (qmul (timeScale P V b) q) upper) :
    Γ ⊢[PRAAx] majorized (qmul (radiusPoint (monus b a) V) q) (multiply (reflectedWidth P V a b) upper) := by
  let t := radiusPoint a b
  let w := radiusPoint (V*monus b a) (P*(a*b))
  let u := timeScale P V b
  let target := multiply (reflectedWidth P V a b) upper
  have hb := le_trans ha hab
  have hPAB : Γ ⊢[PRAAx] le one (P*(a*b)) := by ipra_pos with [hP, ha, hb]
  have contract : Γ ⊢[PRAAx] bounded t one one :=
    bounded_radius_mono _ _ _ _ _ hb (le_refl one) (by ipra_le! with [hab]) (radius_bounded a b hb)
  have unit := fraction_majorized t one one (le_refl one) contract
  have width := fraction_majorized _ _ _ hPAB (radius_bounded (V*monus b a) (P*(a*b)) hPAB)
  have mixed := majorized_multiply w (qmul u q) _ _ width reflected
  have major := majorized_multiply t (qmul w (qmul u q)) _ _ unit mixed
  have read : Γ ⊢[PRAAx] qmul t (qmul w (qmul u q)) ≐ qmul (radiusPoint (monus b a) V) q :=
    (qmul_associative t w (qmul u q)).eqSymm.eqTrans
      ((qmul_associative (qmul t w) u q).eqSymm.eqTrans
        (qmul_congr (weight_readback P V a b hP hV ha hab) (.eqRefl q)))
  have scalar := (multiply_commutative (Γ := Γ) (fraction one one) target).eqTrans
    (RationalSumConstants.multiply_one_right target (multiply_guard _ _))
  exact majorized_congr read scalar major

/-- A paid squared-norm comparison in the original conductor coordinate
yields the detector's lower-root majorant at reflected time V/(P·b),
with its two explicit rounding units. -/
theorem reflected_cell_majorized (q reflected P V a b H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) q))
      (add (weightedNorm reflected (P*b) V) (fraction one (H*H)))) :
    Γ ⊢[PRAAx] majorized (qmul (radiusPoint (monus b a) V) q)
      (multiply (reflectedWidth P V a b) (add (lower reflected (P*b) V H) (fraction two H))) :=
  reciprocal_cell_majorized q _ P V a b hP hV ha hab
    (majorized_of_squared_bound (qmul (timeScale P V b) q) reflected V (P*b) H hV hH paid)

#print axioms width_rescale
#print axioms reciprocal_cell_majorized
#print axioms reflected_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalCellDominance
