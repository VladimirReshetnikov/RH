import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMinorBound

/-! # Apply the trace discriminant estimate at a split column count -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMetricPairing (subst_pairing)
open RationalIntegralBlocks (integerRect integerBasis subst_integerRect)
open RationalIntegralProjection (rank subst_sectionOf)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G A B R Y w u v h q : PTm n}

theorem section_power_at (size : Γ ⊢[PRAAx] q ≐ v*h)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ib : Γ ⊢[PRAAx] integerRect B (u*h) w) (iy : Γ ⊢[PRAAx] integerRect Y w q)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (upper : Γ ⊢[PRAAx] le (rank B (u*h) w) q)
    (cols : Γ ⊢[PRAAx] matEq A (matMul B Y (u*h) w q) (u*h) q) :
    let d := u*h
    let T := basisTraceGram E C h
    let H := traceForm T G u h
    (Γ ⊢[PRAAx] symmetric H d) →
    (Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d w q) d q) H q d d) q d) →
    (Γ ⊢[PRAAx] nonzero (sectionDet R q d)) →
    (Γ ⊢[PRAAx] le (pw (magnitude (determinant T h)) v) (sectionPair R H B q d w)) := by
  intro d T H sym rows nz
  unfold sectionPair
  unfold sectionDet at nz
  ipra_rw [size] at iy using [subst_integerRect]
  ipra_rw [size] at upper
  ipra_rw [size] at cols using [subst_matEq,subst_matMul]
  ipra_rw [size] at rows using [subst_matEq,subst_matMul,subst_transpose]
  ipra_rw [size] at nz using [subst_nonzero,subst_determinant,subst_matMul,subst_sectionOf]
  ipra_rw [size] using [subst_magnitude,subst_determinant,subst_pairing,subst_sectionOf]
  exact section_power field star ic basis pow hh hg ig ib iy ha upper cols sym rows nz

#print axioms section_power_at

end LeanProofs.IPRA.Analysis.RationalMetricGraph
