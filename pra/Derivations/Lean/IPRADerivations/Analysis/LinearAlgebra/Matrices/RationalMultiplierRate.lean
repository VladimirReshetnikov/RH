import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftLogarithm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSign
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalCeilingRate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # A unit bound on the multiplier at a reciprocal ceiling

The operator and scalar rates are charged once per column.
Rounding the reciprocal ceiling costs one additional unit in
the scale of the ceiling, independent of the column count. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open LeanProofs.IPRA.IntOrder (zabs zle_refl)
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (divide positive)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalIntegerNormalization (normalize)
open RationalLogarithmRate (under under_divide_ceiling le_of_under_nonpos top bottom)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k M x A D : PTm n} {a b price : ZT n}

theorem multiplier_bound_of_rates
    (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le one A)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H U m m) (scaleMat (multiply x x) H m m) m)
    (op : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf M)) (denominatorOf M) D b)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat A*(ZT.ofNat k*(a+b)) + ZT.ofNat D*(price+ZT.ofNat one))
      (ZT.ofNat zero)) :
    let Z := normalize (ZT.ofNat (bottom A price)) (top A price)
    let y := multiplier H V U m k M
    Γ ⊢[PRAAx] nonzero y ⋏ bounded (embed (divide y Z)) one one := by
  intro Z y
  have hg := gram_of_pairing hs hp ha
  have rate := under_multiplier hd (compressed_nonzero hg ha)
    (abs_determinant_le_of_operator hs hp hg hx bound) op scalar
  have cap := under_divide_ceiling (X := y) (price := price) (c := ZT.ofNat zero)
    hd hc (le_refl one) rate (by ipra_zle [one] zsl fit)
  refine .andI (multiplier_nonzero hg ha scalar.andE₁.andE₁) ?_
  exact (bounded_embed_iff _ one (le_refl one)).iffMpr
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
      (le_of_under_nonpos (le_refl one) cap (zle_refl _)))

#print axioms multiplier_bound_of_rates

end LeanProofs.IPRA.Analysis.RationalLiftCompression
