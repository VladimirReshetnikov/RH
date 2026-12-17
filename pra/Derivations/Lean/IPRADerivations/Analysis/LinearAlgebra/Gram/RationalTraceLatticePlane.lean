import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # A unimodular lattice with a distinguished vector of norm −N

Order the blocks as the unchanged positive coordinates, the two
coordinates of the plane, and the hyperbolic pairs. On the plane
the off-diagonal blocks are −I and the last diagonal block is −NI.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_neg isBlockAlgMat_scale)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat subst_vcatMat subst_hcatMat)
open RationalBlockRank (stack_field hcat_field blockDiag_field)
open RationalBlockTriangular (zeroMat matNeg subst_zeroMat subst_matNeg)
open RationalBorderScale (border subst_border)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (block_pair identity_pair integer_neg integer_identity integer_zero)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (hyper subst_hyper)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a W g t u h : PTm n}

def middle (N k h : PTm n) :=
  blockDiagMat (identityMat k) (plane (matNeg (border N h) h h) h) k (h+h)

def ambient (N k h r : PTm n) :=
  blockDiagMat (middle N k h) (hyper r) (k+(h+h)) (r+r)

ipra_subst middle [subst_blockDiagMat,subst_identityMat,subst_plane,subst_matNeg,subst_border]
ipra_subst ambient [subst_blockDiagMat,subst_middle,subst_hyper]

theorem ambient_unit (N k h r : PTm n) :
    let G := ambient N k h r
    let d := k+(h+h)+(r+r)
    Γ ⊢[PRAAx] integerMatrix G d ⋏ magnitude (determinant G d) ≐ one := by
  have ip := plane_pair (integer_neg (integer_scale N (integer_identity (Γ := Γ) h)))
  have ih := plane_pair (integer_zero (Γ := Γ) r r)
  have pair := block_pair (block_pair (identity_pair k) ip) ih
  exact .andI pair.andE₁ (pair_magnitude pair)

theorem plane_linear (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a t t h W) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (t+t) (t+t) h (plane W (t*h)) := by
  have neg := isBlockAlgMat_neg (isBlockAlgMat_id E a t h alg)
  have rows := stack_field (hcat_field (isBlockAlgMat_zero E a t t h) neg) (hcat_field neg lin)
  have dim : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  ipra_rw [dim] at rows using [subst_isBlockAlgMat,subst_vcatMat,subst_hcatMat,subst_zeroMat,
    subst_matNeg,subst_identityMat]
  exact rows

theorem ambient_linear (N s t : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    let u := s+(one+one)+(t+t)
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h (ambient N (s*h) h (t*h)) := by
  have w := isBlockAlgMat_neg (isBlockAlgMat_scale (natCode N) (isBlockAlgMat_id E a one h alg))
  have mid := blockDiag_field (isBlockAlgMat_id E a s h alg) (plane_linear alg w)
  have hyp := plane_linear alg (isBlockAlgMat_zero E a t t h)
  have full := blockDiag_field mid hyp
  have dims : Γ ⊢[PRAAx] (s+(one+one))*h ≐ s*h+(h+h) := by ipra_ring
  have twoH : Γ ⊢[PRAAx] (one+one)*h ≐ h+h := by ipra_ring
  have twoR : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  ipra_rw [dims,twoH,twoR,one_mul h] at full using [subst_isBlockAlgMat,subst_blockDiagMat,
    subst_plane,subst_matNeg,subst_identityMat,subst_zeroMat,subst_scaleMat,subst_natCode]
  exact full

/-- Reserve the last positive coordinate for the plane. -/
def lattice (N g t h : PTm n) := ambient N (monus g one*h) h (t*h)

theorem lattice_data (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) :
    let G := lattice N g t h
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h G ⋏ integerMatrix G (u*h) ⋏
      magnitude (determinant G (u*h)) ≐ one := by
  let s := monus g one
  have blocks : Γ ⊢[PRAAx] u ≐ s+(one+one)+(t+t) :=
    size.eqTrans ((congrAdd (congrAdd (eq_add_of_le pos) (.eqRefl _)) (.eqRefl _)).eqTrans
      (by unfold s; ipra_ring))
  have dim : Γ ⊢[PRAAx] u*h ≐ s*h+(h+h)+(t*h+t*h) := by ipra_rw [blocks]; ipra_ring
  refine .andI ?_ ?_
  · ipra_rw [blocks] using [subst_isBlockAlgMat]
    exact ambient_linear N s t alg
  ipra_rw [dim] using [subst_integerMatrix,subst_magnitude,subst_determinant]
  exact ambient_unit N (s*h) h (t*h)

#print axioms lattice_data
#print axioms ambient_unit
#print axioms plane_linear
#print axioms ambient_linear

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
