import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRealMeans
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNaturalSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianShiftCancellation

/-! Sum integer majorants of correlations at a fixed common scale.
A permutation cancellation allows a zero majorant for that row. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul canonical)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_natural)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qsub_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natScale_as_product)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (weight)
open GaussianPositiveDifferences (natural_order positive_trans)
open GaussianRealMeans (normalize scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianRationalNaturalSum (lift lift_at count)

def price (A D v : PTm n) := positive (qsub (naturalPoint A) (qmul (naturalPoint D) v))

ipra_subst price [GaussianPositiveRealArithmetic.subst_positive]

theorem free (X p q : PTm 2) (N J x A D : PTm n)
    (h : Γ ⊢[PRAAx] canceling X p q N J x) :
    Γ ⊢[PRAAx] price A D (sum X N x) := by
  have e := (qmul_congr (.eqRefl (naturalPoint D)) (cancel_row _ _ _ _ _ _ h)).eqTrans (qmul_zero_right _)
  refine positive_congr (Prf.eqTrans ?_ (qsub_congr (.eqRefl _) e.eqSymm)) (positive_natural A)
  unfold naturalPoint
  ipra_gauss_eq

theorem pay (A D v w : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] canonical v)
    (h : Γ ⊢[PRAAx] price w D v) (hw : Γ ⊢[PRAAx] le w (D*A)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint A) v) := by
  have e := normalize D A _ hd (positive_trans (natural_order _ _ hw) h)
  have f := (qmul_congr (.eqRefl (weight one one D)) (natScale_as_product D v).eqSymm).eqTrans
    (scaled_constant _ _ hd hv)
  exact positive_congr (qsub_congr (.eqRefl _) f) e

#print axioms pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
