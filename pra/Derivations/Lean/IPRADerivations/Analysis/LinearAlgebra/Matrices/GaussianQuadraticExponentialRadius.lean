import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotationContraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianQuadraticPairingExponent
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingRadius
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianRationalExponentialMagnitude
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder

/-! # A bound on every exponential partial sum of the quadratic argument

A contraction s/t and two energy bounds a/D and f/D give
the same rational radius s(a+f)/(2tD) at every unit rotation.
No rounding to an integer radius is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression (energy)
open GaussianMinorProjection (rotate)
open GaussianExponentialPolynomialSum (exponent)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (qnormSq qsub bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalReciprocal (bound_congr)
open GaussianPairingRadius (contracted_radius)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalExponentialMagnitude (majorized scalar_sum_majorized of_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianDominantPairAlgebra (radiusPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partial_sum_radius (q a b K : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] bounded q a b) :
    Γ ⊢[PRAAx] majorized (scalarSum q K) (scalarSum (radiusPoint a b) K) := by
  have hr := actual_positive_fraction a b hb
  exact scalar_sum_majorized _ _ K hr (of_representation _ _ _ _ hb hr (radius_real_representation a b hb) h)

def partialBounds (q a b : PTm n) : Fm PTm n :=
  .all (majorized (scalarSum (Syn.shift q) (var 0))
    (scalarSum (radiusPoint (Syn.shift a) (Syn.shift b)) (var 0)))
ipra_subst partialBounds [Syn.subst_shift,Syn.shift_subst]

theorem all_partial_sums (q a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] bounded q a b) : Γ ⊢[PRAAx] partialBounds q a b := by
  unfold partialBounds
  ipra_enter [] with [h,hb]
  exact partial_sum_radius _ _ _ _ hb h

theorem quadratic_radius (X P U C A B : PTm 1) (j i x z a f D s t : PTm n)
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (hD : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] le one t) :
    let y := pairT j (pairT i x)
    let r := inst1 A x
    let k := inst1 B x
    let c := inst1 C x
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (naturalPoint D) (energy (inst1 P y) c k)))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint f) (qmul (naturalPoint D) (energy (inst1 U y) c r)))) →
    (Γ ⊢[PRAAx] contracts (rotate (inst1 U y) r c one z) (inst1 X y) c r k s t) →
    let q := evaluate (exponent (quadratic X P U C A B) (succ (inst1 (bound A B) x)) j i x) z
    Γ ⊢[PRAAx] bounded q (s*(a+f)) (two*t*D) ⋏ partialBounds q (s*(a+f)) (two*t*D) := by
  intro y r k c hp hu cut q
  have op := twist_contraction _ _ _ _ _ _ _ _ hz cut
  have h := contracted_radius _ _ _ _ _ _ _ _ _ _ _ hD ht hp hu op
  have e := bound_congr (pairing_exponent X P U C A B j i x z).eqSymm (.eqRefl _) (.eqRefl _) h
  exact .andI e (all_partial_sums q _ _ (Common.one_le_mul _ _ (Common.one_le_two_mul t ht) hD) e)

#print axioms partial_sum_radius
#print axioms all_partial_sums
#print axioms quadratic_radius

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
