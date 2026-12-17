import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSpanIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceAmbientBound

/-! # Bordered Jacobi formula for a trace metric

A unimodular form over an order becomes a rational trace metric with
a nonunit determinant. The discriminant factors of the original minor
and the section leave precisely the power for the complementary rank.
The lattice index and a positive coefficient determinant remain. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalFrameIndex (adjoin_index removeColumns remove_integer kill_remove)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace integer_hcat)
open RationalIntegralSplitting (rest)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G A X Z u v h j l U R W P F k p q M w : PTm n}

theorem trace_jacobi (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (unit : Γ ⊢[PRAAx] magnitude (determinant G (u*h)) ≐ one)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (size : Γ ⊢[PRAAx] k+k+p+l*h ≐ u*h) (cols : Γ ⊢[PRAAx] p ≐ j*h)
    (iw : Γ ⊢[PRAAx] integerRect W (u*h) p)
    (iu : Γ ⊢[PRAAx] integerRect U (u*h) k) (ir : Γ ⊢[PRAAx] integerRect R k (u*h))
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k (u*h) k) (identityMat k) k k)
    (sf : Γ ⊢[PRAAx] symmetric F q)
    (hw : Γ ⊢[PRAAx] le one w) (hm : Γ ⊢[PRAAx] le one M)
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant F q)) (natCode w)) :
    let b := u*h
    let T := basisTraceGram E C h
    let Δ := magnitude (determinant T h)
    let J := traceForm T G u h
    let W' := removeColumns W U R b p k
    let Y := hcatMat U W' b k p
    let B := pairRows J Y b (k+p)
    let V := rest (jointSection U R B b k (k+p)) (jointRows R B b k (k+p)) b (k+k+p)
    let z := topSection E C G Y B u h (k+p)
    let I := frameIndex W' b p
    let D := determinant (reduced J F P V b q (l*h)) (l*h)
    (Γ ⊢[PRAAx] le one Δ) → (Γ ⊢[PRAAx] symmetric J b) →
    (Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k) →
    (Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p) →
    (Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q) →
    (Γ ⊢[PRAAx] matEq (matMul A X b (v*h) (k+p)) Y b (k+p)) →
    (Γ ⊢[PRAAx] matEq (matMul Y Z b (k+p) (v*h)) A b (v*h)) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J F W P b p q) (p+q)))
      (natCode (w*pw M two*pw Δ j))) →
    (Γ ⊢[PRAAx] integerRect V b (l*h) ⋏
      matEq (cross J U V b k (l*h)) (zeroMat k (l*h)) k (l*h) ⋏
      matEq (cross J W V b p (l*h)) (zeroMat p (l*h)) p (l*h) ⋏ le one z ⋏
      pw (I*z) two*magnitude D ≐ pw M two*pw Δ l*denominatorOf D) := by
  intro b T Δ J W' Y B V z I D hd sj uu uw up ay ya gram
  have it := integer_basis_trace star ic basis
  have ij := integer_traceForm it ig
  have mag := (trace_magnitude it ig).eqTrans ((congrMul (.eqRefl _) unit).eqTrans
    (Common.mul_one_right _))
  have volume := rationalEq_trans (abs_integer _ (determinant_denominator_one _ b ij))
    (rationalEq_of_eq (natCode_congr mag))
  have he := pw_one_le hd u
  have hf := Common.one_le_mul _ _ (Common.one_le_mul _ _ hw (pw_one_le hm two)) (pw_one_le hd j)
  ipra_rcases integral_jacobi sj sf he hf hw size ij iw iu ir ru uu uw up volume border gram
    as ⟨hi,iv,uv,wv,eq⟩
  have ip := remove_integer iw iu ir
  have idx := (adjoin_index iu ir ip ru (kill_remove W p ru)).andE₂
  ipra_rcases trace_section_index field star ic basis pow hh hg ig (integer_hcat iu ip) ha ay ya sj hi
    as ⟨dim,pos,prod,_⟩
  have exactIndex := (congrMul idx.eqSymm (.eqRefl _)).eqTrans prod
  exact .andI iv (.andI uv (.andI wv (.andI pos
    (jacobi_scale hw hi (jacobi_exponents hh size cols dim) exactIndex (.eqRefl _) eq))))

#print axioms trace_jacobi

end LeanProofs.IPRA.Analysis.RationalMetricGraph
