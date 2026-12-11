import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalScaledNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowCell

/-! The reflected detector majorant controls the original low-time
Mellin cell throughout the strip, including the horizontal edges. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalStripNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalSumMajorant (majorized)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add multiply)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaReciprocalCellDominance (reflectedWidth reflected_cell_majorized)
open TwistThetaReciprocalScaledNorm (reflectedError scaled_squared_bound)
open TwistThetaStripMollifierLowCell (cell_squared_bound)
open TwistThetaStripMollifierLowPower (original_squared_upper)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original strip power at a time at most one obeys the same
reflected detector bound as the power on the left boundary. -/
theorem strip_reflected_cell_majorized (v reflected p z R B P V a b A D E H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source z R B two b V)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (hH : Γ ⊢[PRAAx] le one H)
    (poisson : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E))
    (pay : Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p A D) (fraction one (H*H))) :
    let x := powerData z B b V
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul (radiusPoint (monus b a) V) (qmul u v))
      (multiply (reflectedWidth P V a b) (add (lower reflected (P*b) V H) (fraction two H))) := by
  intro x u
  let F := (D*D)*unit p
  have hF := positive_product _ _ (positive_product D D hD hD) (unit_positive p)
  have near := cell_squared_bound u v b V A D p hD cap (original_squared_upper p z R B b V hs)
  have twice : Γ ⊢[PRAAx] le (A*A) (two*(A*A)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (A*A) Common.one_le_two)
  have room : Γ ⊢[PRAAx] rationalLE (fraction (A*A) F) (fraction (two*(A*A)) F) :=
    fraction_order _ _ _ _ hF hF (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right F twice))
  have power := transitive near (add_monotone _ _ _ _ (reflexive (weightedNorm v V b)) room)
  have square := scaled_squared_bound v reflected u p P V b A D E
    hs.andE₂.andE₁.andE₁ hs.andE₂.andE₁.andE₂ hP power poisson
  have loss := add_monotone _ _ _ _ (reflexive (weightedNorm reflected (P*b) V)) pay
  exact reflected_cell_majorized (qmul u v) reflected P V a b H hP hs.andE₂.andE₁.andE₂ ha hab hH
    (transitive square loss)

#print axioms strip_reflected_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalStripNorm
