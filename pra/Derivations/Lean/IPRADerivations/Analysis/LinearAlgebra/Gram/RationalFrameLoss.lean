import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportIsotropic

/-! # A discriminant estimate from the lattice of isotropic columns

It suffices to give a frame B and integral coordinates for both
isotropic families in B. The cost for the second lattice condition
is the index of B in its saturation. The row index is computed
separately from the chosen coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralProjection (rank)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalSupMetric (denominatorOf)
open PairedDiscriminants.TracePair (frameMinor)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (head)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p h d t F G J C N : PTm n}

/-- The part of the section determinant left after removing both lattice indices. -/
def pairingIndex (x : Coordinates n) (G F B p h d r u : PTm n) :=
  sectionPair (x.system (x.compose F p h d r) r r d) G B (r+r) d u

theorem frame_estimate_with_pair (x : Coordinates n) {B Q u L : PTm n}
    (ib : Γ ⊢[PRAAx] integerRect B d u) (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (cap : let P := x.pairingIndex G F B p h d (t*h) u
      (Γ ⊢[PRAAx] le one P) →
      (Γ ⊢[PRAAx] le (magnitude (determinant G d))
        (pw L two * pw P two * denominatorOf (determinant G d))))
    (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let i := frameIndex B d u
    let j := columnIndex B Q d u a
    let D := disc H X b b
    (Γ ⊢[PRAAx] integerRect Q u a) →
    (Γ ⊢[PRAAx] le (rank B d u) a) →
    (Γ ⊢[PRAAx] matEq (x.isotropicPair F p h d r) (matMul B Q d u a) d a) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Y r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ le one i ⋏ le one j ⋏
      le (pw (i*j) two * magnitude D) (pw (frameMinor M N t h * L) two * denominatorOf D)) := by
  intro r z Y M a b H R V X i j D iq upper columns nh gram prod top bot
  have data := x.frame_index hn dim nzG iso nh gram prod top bot
  ipra_rcases data as ⟨iv,ker,inv,nz,eq⟩
  have rows := matEq_trans (x.system_pair dim gram nzG iso)
    (matMul_congr_left G a d d (transpose_congr_matEq columns))
  ipra_rcases section_exact ib iq ig upper rows nz as ⟨hi,hj,hp,fac⟩
  have bound := scaled_section_index nz eq hp fac (cap hp)
  exact .andI iv (.andI ker (.andI inv (.andI hi (.andI hj bound))))

theorem frame_estimate (x : Coordinates n) {B Q u L : PTm n}
    (ib : Γ ⊢[PRAAx] integerRect B d u) (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant G d)) (pw L two * denominatorOf (determinant G d)))
    (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let i := frameIndex B d u
    let j := columnIndex B Q d u a
    let D := disc H X b b
    (Γ ⊢[PRAAx] integerRect Q u a) →
    (Γ ⊢[PRAAx] le (rank B d u) a) →
    (Γ ⊢[PRAAx] matEq (x.isotropicPair F p h d r) (matMul B Q d u a) d a) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Y r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ le one i ⋏ le one j ⋏
      le (pw (i*j) two * magnitude D) (pw (frameMinor M N t h * L) two * denominatorOf D)) := by
  refine x.frame_estimate_with_pair ib ig ?_ hn dim nzG iso
  intro P hp
  have more := le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (pw L two) (pw_one_le hp two))
  exact le_trans cap (mul_le_mul_right _ more)

#print axioms frame_estimate_with_pair
#print axioms frame_estimate

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
