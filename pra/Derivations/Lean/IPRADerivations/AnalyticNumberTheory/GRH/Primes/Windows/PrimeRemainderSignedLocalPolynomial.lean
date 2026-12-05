import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalLocalReadback
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! A single signed local polynomial for the principal base row and
its retained twisted row on the independent fine mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedLocalPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_numerator_norm radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GeneratedExponentTables (count)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold)
open PrimeRemainderOriginalLocalReadback (canceledObservation principal_local_readback retained_local_readback)
open PrimeRemainderOriginalLocalTail
  (principalLocalJet principalLocalTruncation principal_local_length principal_local_block_tail
    retainedLocalJet retainedLocalTruncation retained_local_length retained_local_block_tail)
open PrimeRemainderPhysicalLocalTail (fineThreshold fineTailCap physicalPoint)
open PrimeRemainderPoleDerivativeChart (principalPairCap retainedPairCap)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def truncation (q m o J L s a g K : PTm n) : PTm n :=
  added (retainedLocalTruncation m o J s a g K)
    (scaled (principalLocalTruncation q J L a g K) minusOne) (succ K)

def signedJet (q m o J L s a g S j K : PTm n) : PTm n :=
  qsub (retainedLocalJet m o J s a g S j K) (principalLocalJet q J L a g S j K)

theorem truncation_length (q m o J L s a g K : PTm n) :
    Γ ⊢[PRAAx] length (truncation q m o J L s a g K) ≐ succ K :=
  added_length _ _ _

theorem truncation_evaluation (q m o J L s a g K z : PTm n) :
    Γ ⊢[PRAAx] evaluate (truncation q m o J L s a g K) z ≐
      qsub (evaluate (retainedLocalTruncation m o J s a g K) z)
        (evaluate (principalLocalTruncation q J L a g K) z) := by
  let P := principalLocalTruncation q J L a g K
  let R := retainedLocalTruncation m o J s a g K
  have hP := (scaled_length (Γ := Γ) P minusOne).eqTrans (principal_local_length q J L a g K)
  have read := added_evaluation R (scaled P minusOne) (succ K) z (retained_local_length m o J s a g K) hP
  exact read.eqTrans (qadd_congr (.eqRefl _) ((evaluation_linearity P minusOne z).eqTrans
    (negative_as_minusOne (evaluate P z)).eqSymm))

/-- The original twisted-minus-base sign pairs the retained and principal
canceled observations with the same physical displacement. -/
theorem signed_local_readback (q m o J L s a g S j K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ho : Γ ⊢[PRAAx] lt o (count m)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock m o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hp : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (hr : Γ ⊢[PRAAx] le (two*(g*retainedThreshold m J)) (pw a (num 3)))
    (hfp : Γ ⊢[PRAAx] le (j*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S)
    (hfr : Γ ⊢[PRAAx] le (j*fineThreshold (retainedPairCap m J) (RetainedAxisCenter.centerDenominator m J) (num 256)) S) :
    let t := physicalPoint a g S j
    let P := PrincipalTaylorSplit.source q J (principalStage q J L)
    let R := PrimeRemainderChartCenter.retainedTable s m o J
    Γ ⊢[PRAAx] qmul t (signedJet q m o J L s a g S j K) ≐
      qsub (canceledObservation R J t) (canceledObservation P J t) := by
  intro t P R
  exact (multiplication_difference t (retainedLocalJet m o J s a g S j K)
    (principalLocalJet q J L a g S j K)).eqSymm.eqTrans
      (qsub_congr (retained_local_readback m o J s a g S j K hm ho hs ha hS hr hfr)
        (principal_local_readback q J L a g S j K hq hL ha hS hp hfp))

/-- One degree-(K) polynomial approximates the signed normalized jet
throughout all fine nodes below the common index bound (T). -/
theorem signed_local_block_tail (q m o J L s a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ho : Γ ⊢[PRAAx] lt o (count m)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock m o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hkp : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (hkr : Γ ⊢[PRAAx] le K (pred (termCountFor m J (clock s))))
    (hp : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3)))
    (hr : Γ ⊢[PRAAx] le (g*retainedThreshold m J) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (hfp : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S)
    (hfr : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap m J) (RetainedAxisCenter.centerDenominator m J) (num 256)) S) :
    Γ ⊢[PRAAx] distanceBounded (signedJet q m o J L s a g S j K)
      (evaluate (truncation q m o J L s a g K) (radiusPoint j S))
      (fineTailCap (retainedPairCap m J) (RetainedAxisCenter.centerDenominator m J) (num 256) T K+
        fineTailCap (principalPairCap q J) (num 8*q) (num 16) T K) (pw S (succ K)) := by
  let z := radiusPoint j S
  have p := principal_local_block_tail q J L a g S j T K hq hL ha hS hkp hp hj hfp
  have r := retained_local_block_tail m o J s a g S j T K hm ho hs ha hS hkr hr hj hfr
  have close := distance_difference_same _ _ _ _ _ _ _ (pw_one_le hS (succ K)) r p
  exact distance_congr (.eqRefl _) (truncation_evaluation q m o J L s a g K z).eqSymm
    (.eqRefl _) (.eqRefl _) close

/-- Every fine node is at least the original positive cubic center,
so the canceled quotient can be divided by its actual displacement. -/
theorem physical_point_lower (a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (physicalPoint a g S j) one (pw a (num 3)) := by
  let M := pw a (num 3)
  let F := M*S
  let W := g*S+j*M
  let z := radiusPoint W F
  have hM := pw_one_le ha (num 3)
  have hF := positive_product M S hM hS
  have e : Γ ⊢[PRAAx] physicalPoint a g S j ≐ z :=
    (qadd_congr (radius_rescale g M S hM hS).eqSymm
      ((radius_rescale j S M hS hM).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm S M)))).eqTrans
      (radius_add_same (g*S) (j*M) F hF)
  have order : Γ ⊢[PRAAx] le S W :=
    le_trans (le_congr (one_mul S) (.eqRefl _) (mul_le_mul_right S hg)) (le_add_right _ _)
  have squares := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono order order
  have paid := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono (le_refl (M*M)) squares
  have h := lower_from_representation z (radiusNumerator W) F one M hF hM (radius_represents W F hF)
    (le_congr (by unfold F; ipra_ring)
      (congrMul (.eqRefl (M*M)) (radius_numerator_norm W).eqSymm) paid)
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) h

/-- The normalized exact canceled observation of the principal and
twisted retained charts is approximated at every paid independent fine
node, with one signed Taylor polynomial for the whole block. -/
theorem normalized_canceled_against_local_polynomial (q m o J L s a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ho : Γ ⊢[PRAAx] lt o (count m)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock m o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hkp : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (hkr : Γ ⊢[PRAAx] le K (pred (termCountFor m J (clock s))))
    (hp : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (hr : Γ ⊢[PRAAx] le (two*(g*retainedThreshold m J)) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (hfp : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S)
    (hfr : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap m J) (RetainedAxisCenter.centerDenominator m J) (num 256)) S)
    (hg : Γ ⊢[PRAAx] le one g) :
    let t := physicalPoint a g S j
    let P := PrincipalTaylorSplit.source q J (principalStage q J L)
    let R := PrimeRemainderChartCenter.retainedTable s m o J
    Γ ⊢[PRAAx] distanceBounded (quotient (qsub (canceledObservation R J t) (canceledObservation P J t)) t)
      (evaluate (truncation q m o J L s a g K) (radiusPoint j S))
      (fineTailCap (retainedPairCap m J) (RetainedAxisCenter.centerDenominator m J) (num 256) T K+
        fineTailCap (principalPairCap q J) (num 8*q) (num 16) T K) (pw S (succ K)) := by
  intro t P R
  let z := signedJet q m o J L s a g S j K
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have half (A : PTm n) (h : Γ ⊢[PRAAx] le (two*A) (pw a (num 3))) :
      Γ ⊢[PRAAx] le A (pw a (num 3)) :=
    le_trans (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A htwo)) h
  have atNode := signed_local_readback q m o J L s a g S j K hq hm ho hL hs ha hS hp hr
    (le_trans (mul_le_mul_right _ hj) hfp) (le_trans (mul_le_mul_right _ hj) hfr)
  have inv := reciprocal_identity_of_lower (Γ := Γ) t one (pw a (num 3))
    (le_refl one) (pw_one_le ha (num 3)) (physical_point_lower a g S j ha hg hS)
  have cancel : Γ ⊢[PRAAx] quotient (qsub (canceledObservation R J t) (canceledObservation P J t)) t ≐ z :=
    (qmul_congr atNode.eqSymm (.eqRefl (reciprocal t))).eqTrans
      ((swap_last t z (reciprocal t)).eqTrans
        ((qmul_congr inv (.eqRefl z)).eqTrans
          (GaussianPolynomialDeterminantTerms.one_mul_canonical z (qsub_canonical _ _))))
  exact distance_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (signed_local_block_tail q m o J L s a g S j T K hq hm ho hL hs ha hS hkp hkr
      (half _ hp) (half _ hr) hj hfp hfr)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedLocalPolynomial
