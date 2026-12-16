import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDifferenceBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.PairedDiscriminants

/-! # Upper and lower bounds for paired discriminants in even dimension -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalMetric (qnormSq)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE rationalLE_congr transitive eq_le)
open RationalDeterminantPrimeIntegral (integerMatrix scaled_det_square)
open RationalGramDifference (difference_bound)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (pivotWeight symmetric positivePivots)
open TerminalRowMinorGram (crossGram)
open TerminalRowGramPivotOrder (determinantValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b : PTm n}

theorem scaled_lower (X Y u M Z : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (int : Γ ⊢[PRAAx] integerMatrix Z (two*u))
    (nz : Γ ⊢[PRAAx] nonzero (determinant Z (two*u)))
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) Z (two*u) (two*u))
      (pairing H X Y b (two*u)) (two*u) (two*u)) :
    Γ ⊢[PRAAx] rationalLE (natCode (pw (pw M u) (num 4)))
      (qnormSq (scalarDet (crossGram pivotWeight (columns H X b (two*u))
        (columns H Y b (two*u)) b (two*u) (pairT H b)) (two*u))) :=
  rationalLE_congr (natCode_congr (by ipra_pow_eq))
    (pairing_square X Y _ _ sg pg eq).eqSymm (scaled_det_square M Z _ int nz)

theorem difference_upper (Y V u B L : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (py : Γ ⊢[PRAAx] positivePivots (metricGram H Y b (two*u)) (two*u))
    (pd : Γ ⊢[PRAAx] positivePivots (metricGram H (matSub Y V b (two*u)) b (two*u)) (two*u))
    (eq : Γ ⊢[PRAAx] matEq (metricGram H Y b (two*u)) (metricGram H V b (two*u)) (two*u) (two*u))
    (hl : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] rationalLE (determinant (metricGram H Y b (two*u)) (two*u))
      (normalize (ZT.ofNat B) L)) :
    Γ ⊢[PRAAx] rationalLE (determinantValue pivotWeight
      (columns H (matSub Y V b (two*u)) b (two*u)) b (two*u) (pairT H b))
      (normalize (ZT.ofNat (pw (pw two u) (num 4)*B)) L) := by
  refine transitive (eq_le (gram_value _ _ hb sg pg)) ?_
  have loss : Γ ⊢[PRAAx] pw (num 4) (two*u) ≐ pw (pw two u) (num 4) := by
    ipra_pow_eq
  refine rationalLE_congr (.eqRefl _) ?_ (difference_bound H Y V b _ B L sg pg py pd eq hl cap)
  ipra_rw [loss] using [subst_normalize]

#print axioms scaled_lower
#print axioms difference_upper

end LeanProofs.IPRA.Analysis.RationalMetricPairing
