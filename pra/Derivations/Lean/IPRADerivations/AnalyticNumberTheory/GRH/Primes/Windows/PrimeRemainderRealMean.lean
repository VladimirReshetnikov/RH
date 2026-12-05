import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanRows
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! The complete original character mean at a variable strict-right
rational point in the principal pole collar. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderPrincipalRealLogDerivative (collarScale quotientClock)
open PrimeRemainderRealMeanRows
  (base base_later parameters retained retained_later row_at rowBody subst_parameters)
open PrimeRemainderTwistOrdinal (table)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

theorem subst_collar_scale (σ : Fin n → PTm m) (q J : PTm n) :
    Syn.subst σ (collarScale q J) = collarScale (Syn.subst σ q) (Syn.subst σ J) := by
  simp [collarScale,PrimeRemainderPrincipalRealLogDerivative.poleDenominator,
    PrincipalRightUniformDerivative.valueCap,PrincipalRightUniformDerivative.derivativeCap,
    PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
    PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,PTm.subst_num]

theorem subst_quotient_clock (σ : Fin n → PTm m) (r q J a b : PTm n) :
    Syn.subst σ (quotientClock r q J a b) =
      quotientClock (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quotientClock,PrimeRemainderPrincipalLogDerivative.quotientCost,
    PrimeRemainderPrincipalRealDerivative.derivativeStage,PrimeRemainderPrincipalRealDerivative.pairStage,
    PrimeRemainderPrincipalRealDerivative.valuePrecision,PrimeRemainderPrincipalRealDerivative.meshFactor,
    PrimeRemainderPrincipalRealDerivative.meshError,PrincipalRightUniformDerivative.derivativeCap,
    PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
    PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,PrincipalTaylorStageAgreement.queryStage,
    PrincipalTaylorStageAgreement.observationStage,PrincipalTaylorStageAgreement.firstStage,
    PrincipalTaylorStageAgreement.pairCost,PrincipalTaylorRawTerminalAgreement.subst_cost,
    RetainedLocalComparisonSchedule.degreeStage,RetainedLocalComparisonSchedule.scale,PTm.subst_num]

private theorem compared_rows (p s t u v q d J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b)) (near : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t)
    (hu : Γ ⊢[PRAAx] le (quotientClock p q J (b+g) b) u)
    (hv : Γ ⊢[PRAAx] le (quotientClock p q J (b+g) b) v) :
    Γ ⊢[PRAAx] termsDistance rowBody rowBody (succ (count q)) (parameters s u q d J b g)
      (parameters t v q d J b g) (num 8) (unit p) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let H := lt i (sh (succ (count q)))
  let Δ := H :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] H := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt i (succ (count (sh q))) := by
    simpa only [Δ,H,sh,Syn.shift,PTm.subst_succ,subst_count] using row
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have hd' : Δ ⊢[PRAAx] Primes.prime (sh d) := (AnalyticNumberTheory.Fermat.prime_shift hd).wk
  have odd' : Δ ⊢[PRAAx] par (sh d) ≐ one := (qc_shift_odd ho).wk
  have coprime' : Δ ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := (Gcd.shift_coprime hc).wk
  have hQ : Δ ⊢[PRAAx] le one (sh q*sh d) := Common.one_le_mul _ _ hq'
    (le_trans Common.one_le_two (AnalyticNumberTheory.Mobius.prime_two hd'))
  have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le hb).wk
  have hg' : Δ ⊢[PRAAx] le one (sh g) := (Order.shift_one_le hg).wk
  have h3' : Δ ⊢[PRAAx] le (sh b+sh g) (num 3*sh b) := by
    simpa only [sh,Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num] using (Order.shift_le h3).wk
  have near' : Δ ⊢[PRAAx] le (collarScale (sh q) (sh J)*sh g) (sh b) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,subst_collar_scale] using (Order.shift_le near).wk
  have hu' : Δ ⊢[PRAAx] le (quotientClock (sh p) (sh q) (sh J) (sh b+sh g) (sh b)) (sh u) := by
    simpa only [sh,Syn.shift,PTm.subst_add,subst_quotient_clock] using (Order.shift_le hu).wk
  have hv' : Δ ⊢[PRAAx] le (quotientClock (sh p) (sh q) (sh J) (sh b+sh g) (sh b)) (sh v) := by
    simpa only [sh,Syn.shift,PTm.subst_add,subst_quotient_clock] using (Order.shift_le hv).wk
  let o := entry (table (sh q) (sh d)) i
  have live : Δ ⊢[PRAAx] lt o (count (sh q*sh d)) :=
    (PrimeRemainderTwistValidity.twist_table_live (sh q) (sh d) i hq' hd' odd' coprime' hi).andE₁
  have first := base_later (sh p) (sh s) (sh t) (sh u) (sh v) (sh q) i (sh J) (sh b) (sh g)
    hq' hb' hg' h3' near' hi (Order.shift_le hs).wk (Order.shift_le ht).wk hu' hv'
  have second := retained_later (sh p) (sh s) (sh t) (sh q*sh d) o (sh b) (sh g)
    hQ hb' hg' live (Order.shift_le hs).wk (Order.shift_le ht).wk
  have diff := difference_distance _ _ _ _ (num 4) (num 4) (unit (sh p)) (unit_positive _) first second
  have r := distance_congr (row_at (sh s) (sh u) (sh q) (sh d) (sh J) (sh b) (sh g) i).eqSymm
    (row_at (sh t) (sh v) (sh q) (sh d) (sh J) (sh b) (sh g) i).eqSymm
    (by ipra_ring : Δ ⊢[PRAAx] num 4+num 4 ≐ num 8) (.eqRefl _) diff
  simpa only [Δ,H,i,sh,Syn.shift,subst_parameters,subst_unit,PTm.subst_num,PTm.subst_succ] using r

private theorem totient_inverse_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint (phi q))) one one := by
  let P := phi q
  let V := naturalPoint P
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  exact inverse_bound V one one (le_refl _) (le_refl _) floor

/-- The original subtraction of one is inside the numerator, and the
whole augmented character sum is divided by the original φ(q). -/
def observation (s u q d J b g : PTm n) : PTm n :=
  quotient (qsub (sum rowBody (succ (count q)) (parameters s u q d J b g)) qone) (naturalPoint (phi q))

def rowPrecision (r q : PTm n) : PTm n := r+binaryLength (num 8*succ (count q))

/-- Independent original progression observations and independent
principal report indices yield cofinal observations of the full mean. -/
theorem observations_at_precision (r s t u v q d J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b)) (near : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (hs : Γ ⊢[PRAAx] le (rowPrecision r q) s) (ht : Γ ⊢[PRAAx] le (rowPrecision r q) t)
    (hu : Γ ⊢[PRAAx] le (quotientClock (rowPrecision r q) q J (b+g) b) u)
    (hv : Γ ⊢[PRAAx] le (quotientClock (rowPrecision r q) q J (b+g) b) v) :
    Γ ⊢[PRAAx] distanceBounded (observation s u q d J b g) (observation t v q d J b g) one (unit r) := by
  let N := succ (count q)
  let V := naturalPoint (phi q)
  let p := rowPrecision r q
  let H := unit p
  let P := sum rowBody N (parameters s u q d J b g)
  let Q := sum rowBody N (parameters t v q d J b g)
  have hH : Γ ⊢[PRAAx] le one H := unit_positive p
  have rows := compared_rows p s t u v q d J b g hq hd ho hc hb hg h3 near hs ht hu hv
  have joined : Γ ⊢[PRAAx] distanceBounded P Q (N*num 8) H := sum_distance rowBody rowBody N _ _ _ H hH rows
  have delta := difference_distance P Q qone qone (N*num 8) zero H hH joined (distance_refl_zero qone H hH)
  have scaled := distance_mul_left_one hH (totient_inverse_bound q hq) delta
  have cmp : Γ ⊢[PRAAx] distanceBounded (observation s u q d J b g)
      (observation t v q d J b g) (num 8*N) H :=
    distance_congr (qmul_commutative (reciprocal V) (qsub P qone))
      (qmul_commutative (reciprocal V) (qsub Q qone))
      (by ipra_ring : Γ ⊢[PRAAx] one*(N*num 8+zero) ≐ num 8*N) (.eqRefl _) scaled
  exact dyadic_rescale (binary_length_correct (num 8*N)).andE₁ (le_refl p) cmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMean
