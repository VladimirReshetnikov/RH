import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormRoots
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCells
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Core.BinderTactics

/-! A bound at reciprocal time controls a weighted Gaussian cell.
The width factor is exact for the substitution t ↦ 1/(P·t). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalCellDominance

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply)
open GaussianEuclideanDistanceName (fraction)
open GaussianRadiusBounds (radius_cross unit_radius)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qnormSq)
open GaussianRationalReciprocalCells (imageWidth)
open GaussianRationalSumMajorant (majorized fraction_majorized majorized_multiply majorized_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply multiply_guard)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open GaussianWeightedNormRoots (lower majorized_of_squared_bound)
open GaussianWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scale P·t² at the right endpoint t = b/V. -/
def timeScale (P V b : PTm n) : PTm n := radiusPoint (P*(b*b)) (V*V)

def reflectedWidth (P V a b : PTm n) : PTm n := fraction (V*monus b a) (P*(a*b))

/-- The existing reciprocal lattice is kept in the unscaled coordinate.
Its integral receives the factor 1/P outside the fold. -/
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
  have hb := le_trans ha hab
  have hPAB : Γ ⊢[PRAAx] le one (P*(a*b)) := by ipra_pos with [hP, ha, hb]
  have hVV := positive_product V V hV hV
  have pair := radius_multiply a b (V*d) (P*(a*b)) hb hPAB
  have both := radius_multiply (a*(V*d)) (b*(P*(a*b))) (P*(b*b)) (V*V)
    (positive_product _ _ hb hPAB) hVV
  exact (qmul_congr pair (.eqRefl _)).eqTrans (both.eqTrans
    (radius_cross (C := d) (positive_product _ _ (positive_product _ _ hb hPAB) hVV) hV (by ipra_ring)))

/-- A bound at the rescaled right endpoint gives a cell majorant
weighted by the width of the reciprocal interval. -/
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
  have unit := fraction_majorized t one one (le_refl one) (unit_radius a b hb hab)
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

/-- The squared-norm comparison gives a majorant at reflected time V/(P·b)
with two rounding units. -/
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

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalCellDominance
