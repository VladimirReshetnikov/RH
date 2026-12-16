import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderedDetSquare

/-! # Retaining the integer determinant in the scaled pairing bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram (crossGram)
open GaussianRationalMetric (qnormSq)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open GaussianScalarDeterminant (scalarDet)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (pivotWeight symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H b d : PTm n}

theorem scaled_lower_at (X Y u M Z : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (int : Γ ⊢[PRAAx] integerMatrix Z (two*u))
    (floor : Γ ⊢[PRAAx] le d (magnitude (determinant Z (two*u))))
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) Z (two*u) (two*u))
      (pairing H X Y b (two*u)) (two*u) (two*u)) :
    Γ ⊢[PRAAx] rationalLE (natCode ((pw M (two*u)*d)*(pw M (two*u)*d)))
      (qnormSq (scalarDet (crossGram pivotWeight (columns H X b (two*u))
        (columns H Y b (two*u)) b (two*u) (pairT H b)) (two*u))) :=
  rationalLE_congr (.eqRefl _) (pairing_square X Y _ _ sg pg eq).eqSymm (scaled_det_floor M int floor)

theorem scaled_pairing_exact (X Y m M Z : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (int : Γ ⊢[PRAAx] integerMatrix Z m)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) Z m m) (pairing H X Y b m) m m) :
    Γ ⊢[PRAAx] qnormSq (scalarDet (crossGram pivotWeight (columns H X b m)
      (columns H Y b m) b m (pairT H b)) m) ≐
      natCode (pw (pw M m*magnitude (determinant Z m)) two) :=
  (pairing_square X Y _ m sg pg eq).eqTrans
    ((scaled_det_exact M int).eqTrans (natCode_congr (Common.pw_two _).eqSymm))

#print axioms scaled_lower_at
#print axioms scaled_pairing_exact

end LeanProofs.IPRA.Analysis.RationalMetricPairing
