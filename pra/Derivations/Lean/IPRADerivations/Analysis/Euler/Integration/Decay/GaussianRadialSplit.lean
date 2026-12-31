import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.GaussianEulerPositivePowerChartJacobian
import IPRADerivations.Analysis.Integration.Quadrature.SquareSubstitution.GaussianRationalQuadratureSquareCells
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Recurrence.GaussianNamedGammaHalfShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Splitting a Gaussian exponential at a rational radius

Put H = 2(L+1). The two factors with exponents −LR/(HQ) and
−R/(HQ) recover the original decay with exponent −R/(2Q).
The identity holds for the original names at independent precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.GaussianRadialSplit

open_ipra
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianEulerPositivePowerChartJacobian (fraction_cancel)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (real_fraction_congr qadd ofGaussian_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalQuadratureSquareCells (fraction_add_same)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel reverse_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (L : PTm n) := two*succ L
def growthPoint (L R Q : PTm n) := fraction (L*R) (scale L*Q)
def growthData (L R Q : PTm n) := exponentialInputData constantF (growthPoint L R Q)

ipra_subst scale

theorem scale_positive (L : PTm n) : Γ ⊢[PRAAx] le one (scale L) :=
  Common.one_le_mul _ _ (le_succ_self one) (Common.one_le_succ _)

theorem split (L R Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] qadd (growthPoint L R Q) (fraction R (scale L*Q)) ≐ fraction R (two*Q) := by
  let S := succ L
  let B := scale L*Q
  let P := fraction (L*R) B
  let M := fraction R B
  let K := fraction (R*S) B
  have hS := Common.one_le_succ (Γ := Γ) L
  have h₂ : Γ ⊢[PRAAx] le one (two*Q) := Common.one_le_mul _ _ (le_succ_self one) hQ
  have hB : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (le_succ_self one) hS) hQ
  have clear : Γ ⊢[PRAAx] B ≐ (two*Q)*S := by
    dsimp only [B,scale,S]
    ipra_ring
  have fK : Γ ⊢[PRAAx] K ≐ fraction R (two*Q) :=
    (real_fraction_congr (.eqRefl _) clear).eqTrans (fraction_cancel R (two*Q) S h₂ hS)
  have add : Γ ⊢[PRAAx] qadd P M ≐ K :=
    (fraction_add_same (L*R) R B hB).eqTrans
      (real_fraction_congr (by dsimp only [S]; ipra_ring) (.eqRefl _))
  exact add.eqTrans fK

theorem exponent (L R Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] qadd (growthPoint L R Q) (decayPoint R (two*Q)) ≐ decayPoint R (scale L*Q) := by
  let P := growthPoint L R Q
  let M := fraction R (scale L*Q)
  let K := fraction R (two*Q)
  have hB := Common.one_le_mul _ _ (scale_positive L) hQ
  have mCanonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical M := ofGaussian_canonical _ _ hB
  have difference : Γ ⊢[PRAAx] qsub K P ≐ M :=
    (GaussianRationalSyntheticDivision.qsub_congr (split L R Q hQ).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel P M mCanonical)
  exact (reverse_difference K P).eqTrans (GaussianInverseBinomialRows.negative_congr difference)

/-- The named product exp(LR/(HQ)) exp(−R/(2Q)) is exp(−R/(HQ))
at H=2(L+1), with the original program for each operand. -/
theorem cross (L R Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF decayF decayF) decayF
      (multiplyData decayF decayF (growthData L R Q) (decayData R (two*Q)))
      (decayData R (scale L*Q)) := by
  let x := growthPoint L R Q
  let y := decayPoint R (two*Q)
  let z := decayPoint R (scale L*Q)
  exact GaussianGammaFoldedApproximantBalance.exponential_product_equivalent constantF constantF constantF
    (U constantF x) (U constantF y) (U constantF z) x y z
    (exponential_input _ _ (constant_regular _)) (exponential_input _ _ (constant_regular _))
    (exponential_input _ _ (constant_regular _)) (GaussianNamedGammaHalfShift.constant_sum x y z (exponent L R Q hQ))

theorem decay_sum (L R Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] qadd (decayPoint (L*R) (scale L*Q)) (decayPoint R (scale L*Q)) ≐
      decayPoint R (two*Q) :=
  (QSumTactics.qsum_negative_add _ _).eqSymm.eqTrans
    (GaussianInverseBinomialRows.negative_congr (split L R Q hQ))

theorem decay_product (L R Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF decayF decayF) decayF
      (multiplyData decayF decayF (decayData (L*R) (scale L*Q)) (decayData R (scale L*Q)))
      (decayData R (two*Q)) := by
  let x := decayPoint (L*R) (scale L*Q)
  let y := decayPoint R (scale L*Q)
  let z := decayPoint R (two*Q)
  exact GaussianGammaFoldedApproximantBalance.exponential_product_equivalent constantF constantF constantF
    (U constantF x) (U constantF y) (U constantF z) x y z
    (exponential_input _ _ (constant_regular _)) (exponential_input _ _ (constant_regular _))
    (exponential_input _ _ (constant_regular _)) (GaussianNamedGammaHalfShift.constant_sum x y z (decay_sum L R Q hQ))

#print axioms subst_scale
#print axioms scale_positive
#print axioms split
#print axioms exponent
#print axioms decay_sum
#print axioms decay_product
#print axioms cross

end LeanProofs.IPRA.Analysis.GaussianRadialSplit
