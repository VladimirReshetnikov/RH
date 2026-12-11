import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalScaledNorm
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalFoldMajorant

/-! Read the paid native Poisson norm comparison directly into the
original low-time Mellin row and the detector's reflected majorant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRowBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (source powerF powerData)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalAxisMajorant (dominates dominates_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocalFoldMajorant (scaledWeightedBody scaledWeightedData scaled_weighted_at)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalSumMajorant (majorized_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply recode multiply_guard)
open RationalGaussianEmbedding (embed embed_axis embed_multiply scalarZero)
open RationalGaussianRealPart (embed_congr)
open RationalNormalForm (normalize_fixed_point)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalCellDominance (reflectedWidth width_rescale)
open TwistThetaReciprocalDetectorRows (tagBody tagData tag_at)
open TwistThetaReciprocalScaledNorm (reflectedError original_reflected_cell_majorized)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the exact reflected block tag, a paid squared-theta comparison
dominates the literal original cell at unit mesh weight. -/
theorem original_row_dominated (f : PTm 2) (v p w B P V A N i S prime k q x z H C D E : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hi : Γ ⊢[PRAAx] lt i N)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (half : Γ ⊢[PRAAx] halfReal w B) (cap : Γ ⊢[PRAAx] bounded v C D) :
    let b := timeIndex A N i
    let high := thetaSum f S (succ prime) V (P*b) k q x z
    (Γ ⊢[PRAAx] source w B b V) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm high V (P*b)) E)) →
    (Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p C D) (fraction one (H*H))) →
    let input := powerData w B b V
    let u := ap2 powerF (squarePrecision powerF p input) input
    (Γ ⊢[PRAAx] dominates (qmul (radiusPoint one V) (qmul u v))
      (inst2 (scaledWeightedBody (tagBody f)) i (scaledWeightedData P V A N (tagData P V A N S prime k q x z H)))) := by
  intro b high hs poisson pay input u
  let a := timeIndex A N (succ i)
  let y := tagData P V A N S prime k q x z H
  let r := add (lower high (P*b) V H) (fraction two H)
  let s := multiply (reflectedWidth P V a b) r
  let out := inst2 (scaledWeightedBody (tagBody f)) i (scaledWeightedData P V A N y)
  have ha : Γ ⊢[PRAAx] le one a := le_trans hA (le_add_right A _)
  have step : Γ ⊢[PRAAx] b ≐ succ a :=
    (congrAdd (.eqRefl A) (Common.monus_succ_of_lt hi)).eqTrans (add_succ A _)
  have hab := le_congr (.eqRefl a) step.eqSymm (le_succ_self a)
  have hb := le_trans ha hab
  have oneStep : Γ ⊢[PRAAx] monus b a ≐ one :=
    (congrMonus step (.eqRefl a)).eqTrans
      ((congrMonus (succ_eq_add_one a) (.eqRefl a)).eqTrans (add_monus' one a))
  have dominated := original_reflected_cell_majorized v high p w B P V a b C D E H hs half hP hD cap ha hab hH poisson pay
  have normalize := qmul_congr (radius_congr oneStep (.eqRefl V)) (.eqRefl (qmul u v))
  have read : Γ ⊢[PRAAx] out ≐ embed s :=
    (scaled_weighted_at (tagBody f) P V A N y i hP).eqTrans
      ((qmul_congr (tag_at f P V A N S prime k q x z H i) (embed_congr (width_rescale P V a b hP ha hb))).eqTrans
        ((embed_multiply r (reflectedWidth P V a b)).eqSymm.eqTrans
          (embed_congr (multiply_commutative r (reflectedWidth P V a b)))))
  have real : Γ ⊢[PRAAx] fstT (embed s) ≐ s :=
    (fst_pair (recode s) scalarZero).eqTrans (normalize_fixed_point s (multiply_guard _ _))
  exact dominates_congr (.eqRefl _) read.eqSymm
    (.andI (embed_axis s) (majorized_congr normalize real.eqSymm dominated))

#print axioms original_row_dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRowBound
