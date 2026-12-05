import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedLocalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity

/-! The original augmented signed local mean consists of the retained
twists, the retained base rows, and the one principal base row. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedLocalMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_represents)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (sum_distance)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalLowerBounds (lower_from_representation reciprocal_identity_of_lower inverse_bound)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderLocalPolynomialFold (fold fold_length)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold)
open PrimeRemainderOriginalLocalReadback (canceledObservation principal_local_readback)
open PrimeRemainderOriginalLocalTail (principalLocalTruncation principalLocalJet principal_local_length principal_local_block_tail)
open PrimeRemainderPhysicalLocalTail (physicalPoint fineThreshold fineTailCap)
open PrimeRemainderPoleDerivativeChart (principalPairCap retainedPairCap)
open PrimeRemainderRetainedLocalRows (polynomials ordinalsReady observation observation_against_fold)
open PrimeRemainderSignedLocalPolynomial (physical_point_lower)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorEvaluationName (clock)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseOrdinals (q : PTm n) : PTm n := sequence (var 0) (count q) zero

ipra_subst baseOrdinals
ipra_subst PrimeRemainderTwistOrdinal.table

theorem base_ordinal_at (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] entry (baseOrdinals q) i ≐ i := by
  simpa [baseOrdinals,inst2] using sequence_decode (var 0) (x := (zero : PTm n)) hi

/-- The original retained chart clock is paid at each listed ordinal. -/
def centersPaid (q J s O N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    le (RetainedAxisCenter.centerClock (Syn.shift q) (entry (Syn.shift O) (var 0)) (Syn.shift J)) (Syn.shift s))

theorem base_ordinals_ready (q J s : PTm n)
    (hPaid : Γ ⊢[PRAAx] centersPaid q J s (baseOrdinals q) (count q)) :
    Γ ⊢[PRAAx] ordinalsReady q J s (baseOrdinals q) (count q) := by
  ipra_enter [hi] using [ordinalsReady]
  have o := base_ordinal_at (Syn.shift q) (var 0) hi
  refine .andI (lt_congr o.eqSymm (.eqRefl _) hi) (.impE ?_ hi)
  simpa only [Syn.shift, GeneratedExponentTables.subst_count, subst_baseOrdinals] using hPaid.allOpen.wk

theorem twist_ordinals_ready (q d J s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hPaid : Γ ⊢[PRAAx] centersPaid (q*d) J s (PrimeRemainderTwistOrdinal.table q d) (succ (count q))) :
    Γ ⊢[PRAAx] ordinalsReady (q*d) J s (PrimeRemainderTwistOrdinal.table q d) (succ (count q)) := by
  ipra_enter [hi] with [hq,hd,ho] using [ordinalsReady]
  have hC : Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift q) (Syn.shift d) ≐ one := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
      one, PTm.subst_succ, PTm.subst_zero] using hc.shift
  refine .andI
    (PrimeRemainderTwistValidity.twist_table_live (Syn.shift q) (Syn.shift d) (var 0) hq hd ho hC.wk hi).andE₁
    (.impE ?_ hi)
  simpa only [Syn.shift, GeneratedExponentTables.subst_count, subst_table,
    PTm.subst_mul, PTm.subst_succ] using hPaid.allOpen.wk

def principalValue (q J L t : PTm n) : PTm n :=
  quotient (canceledObservation (PrincipalTaylorSplit.source q J (principalStage q J L)) J t) t

def signedObservation (q d J L sBase sTwist a g S j : PTm n) : PTm n :=
  let N := count q
  let tw := observation (q*d) J sTwist a g S j (PrimeRemainderTwistOrdinal.table q d) (succ N)
  let base := observation q J sBase a g S j (baseOrdinals q) N
  qsub tw (qadd base (principalValue q J L (physicalPoint a g S j)))

def signedPolynomial (q d J L sBase sTwist a g K : PTm n) : PTm n :=
  let N := count q
  let D := succ K
  let tw := fold (polynomials (q*d) J sTwist a g K (PrimeRemainderTwistOrdinal.table q d) (succ N)) D (succ N)
  let base := fold (polynomials q J sBase a g K (baseOrdinals q) N) D N
  let p := principalLocalTruncation q J L a g K
  added tw (scaled (added base p D) minusOne) D

def meanFactor (q : PTm n) : PTm n := reciprocal (naturalPoint (phi q))
def meanCorrection (q a g S j : PTm n) : PTm n :=
  qmul (meanFactor q) (reciprocal (qadd qone (physicalPoint a g S j)))
def normalizedObservation (q d J L sBase sTwist a g S j : PTm n) : PTm n :=
  qadd (qmul (meanFactor q) (signedObservation q d J L sBase sTwist a g S j)) (meanCorrection q a g S j)
def normalizedPolynomial (q d J L sBase sTwist a g K : PTm n) : PTm n :=
  scaled (signedPolynomial q d J L sBase sTwist a g K) (meanFactor q)

def retainedTailCost (q J T K : PTm n) : PTm n :=
  fineTailCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) T K
def principalTailCost (q J T K : PTm n) : PTm n :=
  fineTailCap (principalPairCap q J) (num 8*q) (num 16) T K
def tailCost (q d J T K : PTm n) : PTm n :=
  succ (count q)*retainedTailCost (q*d) J T K+(count q*retainedTailCost q J T K+principalTailCost q J T K)

theorem normalized_polynomial_length (q d J L sBase sTwist a g K : PTm n) :
    Γ ⊢[PRAAx] length (normalizedPolynomial q d J L sBase sTwist a g K) ≐ succ K :=
  (scaled_length _ _).eqTrans (added_length _ _ _)

private theorem mean_factor_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (meanFactor q) one one := by
  let P := phi q
  let V := naturalPoint P
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor := lower_from_representation V (radiusNumerator P) one one one (le_refl one) (le_refl one)
    (radius_represents P one (le_refl one))
    (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
      (Common.mul_le_mul hphi hphi))
  exact inverse_bound V one one (le_refl one) (le_refl one) floor

private theorem principal_value_against (q J L a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (hc : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (hf : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S) :
    Γ ⊢[PRAAx] distanceBounded (principalValue q J L (physicalPoint a g S j))
      (evaluate (principalLocalTruncation q J L a g K) (radiusPoint j S))
      (principalTailCost q J T K) (pw S (succ K)) := by
  let t := physicalPoint a g S j
  let v := principalLocalJet q J L a g S j K
  let u := g*principalThreshold q J
  have e := principal_local_readback q J L a g S j K hq hL ha hS hc (le_trans (mul_le_mul_right _ hj) hf)
  have inv := reciprocal_identity_of_lower (Γ := Γ) t one (pw a (num 3))
    (le_refl one) (pw_one_le ha (num 3)) (physical_point_lower a g S j ha hg hS)
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v :=
    GaussianRationalNaturalScale.natScale_canonical _ _
  have read : Γ ⊢[PRAAx] principalValue q J L t ≐ v :=
    (qmul_congr e.eqSymm (.eqRefl (reciprocal t))).eqTrans ((swap_last t v (reciprocal t)).eqTrans
      ((qmul_congr inv (.eqRefl v)).eqTrans (one_mul_canonical v canon)))
  have room := le_trans (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u (Common.one_le_two (Γ := Γ)))) hc
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (principal_local_block_tail q J L a g S j T K hq hL ha hS hk room hj hf)

/-- At every paid fine node the actual signed original chart sum is
approximated by the evaluation of one finite polynomial. The retained
twists have positive weight and both base parts have negative weight. -/
theorem signed_observation_against_polynomial (q d J L sBase sTwist a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hkp : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (hkb : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock sBase))))
    (hkt : Γ ⊢[PRAAx] le K (pred (termCountFor (q*d) J (clock sTwist))))
    (hcp : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (hcb : Γ ⊢[PRAAx] le (two*(g*retainedThreshold q J)) (pw a (num 3)))
    (hct : Γ ⊢[PRAAx] le (two*(g*retainedThreshold (q*d) J)) (pw a (num 3)))
    (hfp : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S)
    (hfb : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S)
    (hft : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap (q*d) J) (RetainedAxisCenter.centerDenominator (q*d) J) (num 256)) S)
    (hb : Γ ⊢[PRAAx] ordinalsReady q J sBase (baseOrdinals q) (count q))
    (ht : Γ ⊢[PRAAx] ordinalsReady (q*d) J sTwist (PrimeRemainderTwistOrdinal.table q d) (succ (count q))) :
    Γ ⊢[PRAAx] distanceBounded (signedObservation q d J L sBase sTwist a g S j)
      (evaluate (signedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (tailCost q d J T K) (pw S (succ K)) := by
  let N := count q
  let D := succ K
  let z := radiusPoint j S
  let tw := fold (polynomials (q*d) J sTwist a g K (PrimeRemainderTwistOrdinal.table q d) (succ N)) D (succ N)
  let base := fold (polynomials q J sBase a g K (baseOrdinals q) N) D N
  let p := principalLocalTruncation q J L a g K
  let b := added base p D
  have denom := pw_one_le hS (succ K)
  have nearB := observation_against_fold q J sBase a g S j T K (baseOrdinals q) N
    (Common.pos_of_one_le hq) ha hg hS hkb hcb hj hfb hb
  have nearT := observation_against_fold (q*d) J sTwist a g S j T K (PrimeRemainderTwistOrdinal.table q d) (succ N)
    (Common.pos_mul (Common.pos_of_one_le hq) (Common.pos_of_one_le hd)) ha hg hS hkt
    hct hj hft ht
  have nearP := principal_value_against q J L a g S j T K hq hL ha hg hS hkp hcp hj hfp
  have both := sum_distance _ _ _ _ _ _ _ denom nearB nearP
  have signed := distance_difference_same _ _ _ _ _ _ _ denom nearT both
  have atBase := added_evaluation (Γ := Γ) base p D z (fold_length _ _ _) (principal_local_length q J L a g K)
  have atTw := added_evaluation (Γ := Γ) tw (scaled b minusOne) D z (fold_length _ _ _)
    ((scaled_length b minusOne).eqTrans (added_length _ _ _))
  have eval : Γ ⊢[PRAAx] evaluate (signedPolynomial q d J L sBase sTwist a g K) z ≐
      qsub (evaluate tw z) (qadd (evaluate base z) (evaluate p z)) :=
    atTw.eqTrans ((qadd_congr (.eqRefl _) ((evaluation_linearity b minusOne z).eqTrans
      (negative_as_minusOne (evaluate b z)).eqSymm)).eqTrans (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) atBase))
  exact distance_congr (.eqRefl _) eval.eqSymm (.eqRefl _) (.eqRefl _) signed

/-- The totient normalization and the exact positive mean correction
remain explicit in the original local comparison. -/
theorem normalized_observation_against_polynomial (q d J L sBase sTwist a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hkp : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (hkb : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock sBase))))
    (hkt : Γ ⊢[PRAAx] le K (pred (termCountFor (q*d) J (clock sTwist))))
    (hcp : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (hcb : Γ ⊢[PRAAx] le (two*(g*retainedThreshold q J)) (pw a (num 3)))
    (hct : Γ ⊢[PRAAx] le (two*(g*retainedThreshold (q*d) J)) (pw a (num 3)))
    (hfp : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S)
    (hfb : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S)
    (hft : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap (q*d) J) (RetainedAxisCenter.centerDenominator (q*d) J) (num 256)) S)
    (hb : Γ ⊢[PRAAx] ordinalsReady q J sBase (baseOrdinals q) (count q))
    (ht : Γ ⊢[PRAAx] ordinalsReady (q*d) J sTwist (PrimeRemainderTwistOrdinal.table q d) (succ (count q))) :
    Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J L sBase sTwist a g S j)
      (qadd (evaluate (normalizedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S)) (meanCorrection q a g S j))
      (tailCost q d J T K) (pw S (succ K)) := by
  let den := pw S (succ K)
  let B := tailCost q d J T K
  let c := meanCorrection q a g S j
  have hDen := pw_one_le hS (succ K)
  have original := signed_observation_against_polynomial q d J L sBase sTwist a g S j T K
    hq hd hL ha hg hS hj hkp hkb hkt hcp hcb hct hfp hfb hft hb ht
  have paid := distance_mul_left_one hDen (mean_factor_bound q hq) original
  have total := sum_distance _ _ c c _ zero den hDen paid (distance_refl_zero c den hDen)
  have p := (evaluation_linearity (Γ := Γ) (signedPolynomial q d J L sBase sTwist a g K) (meanFactor q) (radiusPoint j S)).eqSymm
  exact distance_congr (.eqRefl _) (qadd_congr p (.eqRefl c)) (by ipra_ring : Γ ⊢[PRAAx] one*B+zero ≐ B)
    (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedLocalMean
