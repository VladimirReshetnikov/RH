import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshPrincipalClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalPolynomialClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedNamedChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteTransform

/-! The corrected local polynomial at every actual fine vertex, with
explicit chart and Euler stages for the same original samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshCorrectedChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterClock (comparisonClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial)
open PrimeRemainderCorrectedNamedChart (nameClock named_mean_against_corrected_chart)
open PrimeRemainderEulerMeanAlignment (principalPrecision)
open PrimeRemainderFineMeshChartClock (meshStage)
open PrimeRemainderFineMeshPrincipalClock (principalMeshStage signed_observation_against_name_at_mesh)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderLocalPolynomialClock (localCenterStage ordinals_ready_at_stage)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold)
open PrimeRemainderPhysicalLocalTail (fineThreshold)
open PrimeRemainderPoleDerivativeChart (principalPairCap retainedPairCap)
open PrimeRemainderPrincipalLogDerivative (reportLength report_stage_late report_length_large)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeRemainderSignedLocalMean (tailCost normalized_observation_against_polynomial)
open PrimeRemainderVariableFiniteEulerMesh (meshPrecision finiteCutoff logClock)
open PrimeRemainderVariableFiniteTransform (transformedObservation transformed_observation_at_mesh workingPrecision)
open PrincipalRightVaryingMomentName (momentClock)
open QuarticTaylorBudgets (termCountFor strictBinaryLength strictBinaryLength_positive anchor_positive termCountFor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorEvaluationName (clock clock_cofinal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original local radius assumptions for the principal, base
retained, and twisted retained charts. -/
def radiusFloors (q d J a g S T : PTm n) : Fm PTm n :=
  le (two*(g*principalThreshold q J)) (pw a (num 3)) ⋏
  le (two*(g*retainedThreshold q J)) (pw a (num 3)) ⋏
  le (two*(g*retainedThreshold (q*d) J)) (pw a (num 3)) ⋏
  le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S ⋏
  le (T*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S ⋏
  le (T*fineThreshold (retainedPairCap (q*d) J) (RetainedAxisCenter.centerDenominator (q*d) J) (num 256)) S

/-- A late Taylor stage supplies every coefficient through the requested order. -/
theorem degree_paid (q J s K : PTm n) (hs : Γ ⊢[PRAAx] le K s) :
    Γ ⊢[PRAAx] le K (pred (termCountFor q J s)) := by
  let a := anchor J
  let M := pw two (num 11)*succ q*pw (succ a) two
  let v := pw two (num 7)*a
  let t := strictBinaryLength (two*M*v)
  have hv : Γ ⊢[PRAAx] le one v := positive_product _ _ (pw_one_le Common.one_le_two _) (anchor_positive J)
  have hFirst : Γ ⊢[PRAAx] le (succ K) (s+t) :=
    le_congr (succ_eq_add_one K).eqSymm (.eqRefl _) (add_le_add₂ hs (strictBinaryLength_positive _))
  have hProduct : Γ ⊢[PRAAx] le (s+t) (v*(s+t)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hv)
  have hTerm : Γ ⊢[PRAAx] le (succ K) (termCountFor q J s) := le_trans hFirst hProduct
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J s)) hTerm)

/-- The named transform at a physical vertex has the actual corrected
polynomial's local error. The proof selects the required original
Taylor degrees from the same independently later observation clocks. -/
theorem named_mean_against_corrected_polynomial_at_mesh
    (r p v c q d J u sBase sTwist a g S T j K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j T)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hNear : Γ ⊢[PRAAx] le (collarScale q J*meshIncrement a g S j) (meshBase a S))
    (hRadius : Γ ⊢[PRAAx] radiusFloors q d J a g S T)
    (hBase : Γ ⊢[PRAAx] le (meshStage r q d J a g S (succ T)) sBase)
    (hTwist : Γ ⊢[PRAAx] le (meshStage r q d J a g S (succ T)) sTwist)
    (hp : Γ ⊢[PRAAx] le (meshStage r q d J a g S (succ T)) p)
    (hv : Γ ⊢[PRAAx] le (principalPrecision r q (meshBase a S)) v)
    (hu : Γ ⊢[PRAAx] le (principalMeshStage r q J a g S (succ T)) u)
    (hCenter : Γ ⊢[PRAAx] le (comparisonClock r q J) c)
    (hBaseCenter : Γ ⊢[PRAAx] le (localCenterStage q d J) sBase)
    (hTwistCenter : Γ ⊢[PRAAx] le (localCenterStage q d J) sTwist)
    (hKu : Γ ⊢[PRAAx] le K u) (hKb : Γ ⊢[PRAAx] le K sBase) (hKt : Γ ⊢[PRAAx] le K sTwist)
    (hr : Γ ⊢[PRAAx] le (nameClock q a S K) r) :
    Γ ⊢[PRAAx] distanceBounded (namedTarget p v c q d J a g S j)
      (evaluate (correctedPolynomial q d J (reportLength u) sBase sTwist a g K) (radiusPoint j S))
      (one+(tailCost q d J T K+pw T (succ K))) (pw S (succ K)) := by
  let L := reportLength u
  have hNamed := signed_observation_against_name_at_mesh r p v c q d J u sBase sTwist a g S (succ T) j
    hq hd ho hc ha hg hS (Order.lt_succ_of_le hj) h3 hNear hBase hTwist hp hv hu hCenter
  have hd' := le_trans Common.one_le_two hd.andE₁
  have hOrdinals := ordinals_ready_at_stage q d J sBase sTwist hq hd ho hc hBaseCenter hTwistCenter
  have hkp := degree_paid q J (principalStage q J L) K (le_trans hKu (report_stage_late q J u hq))
  have hkb := degree_paid q J (clock sBase) K (le_trans hKb (clock_cofinal sBase))
  have hkt := degree_paid (q*d) J (clock sTwist) K (le_trans hKt (clock_cofinal sTwist))
  have hLocal := normalized_observation_against_polynomial q d J L sBase sTwist a g S j T K
    hq hd' (report_length_large u) ha hg hS hj hkp hkb hkt
    hRadius.andE₁ hRadius.andE₂.andE₁ hRadius.andE₂.andE₂.andE₁
    hRadius.andE₂.andE₂.andE₂.andE₁ hRadius.andE₂.andE₂.andE₂.andE₂.andE₁ hRadius.andE₂.andE₂.andE₂.andE₂.andE₂
    hOrdinals.andE₁ hOrdinals.andE₂
  exact named_mean_against_corrected_chart q d J L sBase sTwist a g S j T K (tailCost q d J T K) p v c r
    hq ha hS hj hr hNamed hLocal

/-- The finite transformed Euler observation inherits the corrected
polynomial comparison on the same denominator, after one dyadic payment. -/
theorem finite_mean_against_corrected_polynomial_at_mesh
    (q d J L sBase sTwist a g S T j K X floor p c s v : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision (binaryLength (pw S (succ K))) a) q d a g S (succ T)) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (meshBase a S)) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (meshBase a S) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s (meshBase a S) X) p) (hv : Γ ⊢[PRAAx] le s v)
    (hNamed : Γ ⊢[PRAAx] distanceBounded (namedTarget s v c q d J a g S j)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (one+(tailCost q d J T K+pw T (succ K))) (pw S (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g S j X floor p c)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (one+(one+(tailCost q d J T K+pw T (succ K)))) (pw S (succ K)) := by
  let D := pw S (succ K)
  let r := binaryLength D
  have hD := pw_one_le hS (succ K)
  have hU := unit_positive (Γ := Γ) r
  have finite := transformed_observation_at_mesh r q d J a g S (succ T) j X floor p c s v
    hq ha hg hS (Order.lt_succ_of_le hj) hs hX hf hp hv
  have paid : Γ ⊢[PRAAx] le (one*D) (one*unit r) :=
    mul_le_mul_left one (binary_length_correct D).andE₁
  exact distance_triangle_same _ _ _ _ _ _ hD
    (distance_radius_mono _ _ _ _ _ _ hU hD paid finite) hNamed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshCorrectedChart
