import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalChartSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalPolynomialFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalPolynomial
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! Fold the exact original retained local chart polynomials in a
prescribed finite ordinal order. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedLocalRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (retainedTable)
open PrimeRemainderLocalPolynomialFold (fold fold_evaluation lengthRows sumValues valueBody value_row_at)
open PrimeRemainderOriginalGermJet (retainedThreshold)
open PrimeRemainderOriginalLocalReadback (canceledObservation retained_local_readback)
open PrimeRemainderOriginalLocalTail (retainedLocalJet retainedLocalTruncation retained_local_length retained_local_block_tail)
open PrimeRemainderPhysicalLocalTail (fineThreshold fineTailCap physicalPoint)
open PrimeRemainderPoleDerivativeChart (retainedPairCap)
open PrimeRemainderSignedLocalPolynomial (physical_point_lower)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def polySchema : PTm 8 :=
  retainedLocalTruncation (var 1) (entry (var 7) (var 0)) (var 2) (var 3) (var 4) (var 5) (var 6)
private def polyBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) polySchema
private def polyData (q J s a g K O : PTm n) : PTm n := pairVector 6 ![q,J,s,a,g,K,O]

def polynomials (q J s a g K O N : PTm n) : PTm n := sequence polyBody N (polyData q J s a g K O)

ipra_subst polyData [pairVector]
ipra_subst polynomials

theorem polynomial_at (q J s a g K O N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polynomials q J s a g K O N) i ≐ retainedLocalTruncation q (entry O i) J s a g K := by
  have h := subst_pairVector_eq (Γ := Γ) polySchema i ![q,J,s,a,g,K,O]
  have r : Γ ⊢[PRAAx] inst2 polyBody i (polyData q J s a g K O) ≐
      retainedLocalTruncation q (entry O i) J s a g K := by
    change Γ ⊢[PRAAx] inst2 polyBody i (polyData q J s a g K O) ≐ Syn.subst ![i,q,J,s,a,g,K,O] polySchema at h
    simpa [polySchema] using h
  exact (sequence_decode polyBody hi).eqTrans r

theorem polynomial_rows_length (q J s a g K O N : PTm n) :
    Γ ⊢[PRAAx] lengthRows (polynomials q J s a g K O N) (succ K) N := by
  ipra_enter [hi]
  exact (congrFst (polynomial_at _ _ _ _ _ _ _ _ _ hi)).eqTrans (retained_local_length _ _ _ _ _ _ _)

def normalizedValue (q o J s t : PTm n) : PTm n :=
  quotient (canceledObservation (retainedTable s q o J) J t) t

ipra_subst normalizedValue

private def valueSchema : PTm 9 := normalizedValue (var 1) (entry (var 8) (var 0))
  (var 2) (var 3) (physicalPoint (var 4) (var 5) (var 6) (var 7))
private def valueBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) valueSchema
private def valueData (q J s a g S j O : PTm n) : PTm n := pairVector 7 ![q,J,s,a,g,S,j,O]

def observation (q J s a g S j O N : PTm n) : PTm n := sum valueBody N (valueData q J s a g S j O)

ipra_subst valueData [pairVector]
ipra_subst observation

private theorem value_at (q J s a g S j O i : PTm n) :
    Γ ⊢[PRAAx] inst2 valueBody i (valueData q J s a g S j O) ≐
      normalizedValue q (entry O i) J s (physicalPoint a g S j) := by
  have h := subst_pairVector_eq (Γ := Γ) valueSchema i ![q,J,s,a,g,S,j,O]
  change Γ ⊢[PRAAx] inst2 valueBody i (valueData q J s a g S j O) ≐ Syn.subst ![i,q,J,s,a,g,S,j,O] valueSchema at h
  simpa [valueSchema] using h

/-- Each listed original ordinal is live and the common retained clock
pays its original chart-center requirement. -/
def ordinalsReady (q J s O N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ lt (entry (Syn.shift O) (var 0)) (count (Syn.shift q)) ⋏
    le (RetainedAxisCenter.centerClock (Syn.shift q) (entry (Syn.shift O) (var 0)) (Syn.shift J)) (Syn.shift s))

private theorem retained_value_readback (q o J s a g S j K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] le (two*(g*retainedThreshold q J)) (pw a (num 3)))
    (hf : Γ ⊢[PRAAx] le (j*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S) :
    Γ ⊢[PRAAx] normalizedValue q o J s (physicalPoint a g S j) ≐ retainedLocalJet q o J s a g S j K := by
  let t := physicalPoint a g S j
  let v := retainedLocalJet q o J s a g S j K
  have e := retained_local_readback q o J s a g S j K hq ho hs ha hS hc hf
  have inv := reciprocal_identity_of_lower (Γ := Γ) t one (pw a (num 3))
    (le_refl one) (pw_one_le ha (num 3)) (physical_point_lower a g S j ha hg hS)
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v :=
    GaussianRationalNaturalScale.natScale_canonical _ _
  exact (qmul_congr e.eqSymm (.eqRefl (reciprocal t))).eqTrans ((swap_last t v (reciprocal t)).eqTrans
    ((qmul_congr inv (.eqRefl v)).eqTrans (one_mul_canonical v canon)))

namespace LocalBudget

ipra_subst RetainedTaylorValueLipschitz.cap
ipra_subst RetainedEulerCenterReadback.lipschitz
ipra_subst RetainedEulerCenterReadback.squareCap
ipra_subst NonrealEulerApproximateCenterPayment.shiftDenominator
  [NonrealEulerCenterPayment.cubeScale, NonrealEulerCenterPayment.requiredDenominator]
ipra_subst RetainedNonrealAxisCenter.shift
ipra_subst RetainedAxisCenter.centerDenominator

end LocalBudget

ipra_subst PrimeRemainderGermDerivative.coefficientCap
ipra_subst PrimeRemainderShiftedQuotientJet.shiftDenominator
ipra_subst PrimeRemainderPhysicalGermScale.meshThreshold
ipra_subst PrimeRemainderPoleDerivativeChart.retainedPairCap [PrimeRemainderOriginalChartNormalization.retainedCap]
ipra_subst PrimeRemainderOriginalGermJet.retainedThreshold
ipra_subst PrimeRemainderPhysicalLocalTail.fineThreshold [PrimeRemainderLocalQuotientTail.localThreshold]
namespace FineBudget
ipra_subst PrimeRemainderComputedQuotientTail.tailCap
end FineBudget
ipra_subst PrimeRemainderPhysicalLocalTail.fineTailCap [PrimeRemainderLocalQuotientTail.localTailCap]

private def tailCap (q J T K : PTm n) : PTm n :=
  fineTailCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) T K

ipra_subst tailCap

/-- The actual ordered retained observations are approximated by the
evaluation of the sum of their original local Taylor polynomials. -/
theorem observation_against_fold (q J s a g S j T K O N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock s))))
    (hc : Γ ⊢[PRAAx] le (two*(g*retainedThreshold q J)) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (hf : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S)
    (hReady : Γ ⊢[PRAAx] ordinalsReady q J s O N) :
    Γ ⊢[PRAAx] distanceBounded (observation q J s a g S j O N)
      (evaluate (fold (polynomials q J s a g K O N) (succ K) N) (radiusPoint j S))
      (N*tailCap q J T K) (pw S (succ K)) := by
  let C := polynomials q J s a g K O N
  let z := radiusPoint j S
  let x := valueData q J s a g S j O
  let y := pairT C z
  let D := pw S (succ K)
  let A := tailCap q J T K
  have rows : Γ ⊢[PRAAx] termsDistance valueBody PrimeRemainderLocalPolynomialFold.valueBody N x y A D := by
    ipra_enter [hi] with [hq,ha,hg,hS,hk,hc,hj,hf] using [x,y,C,z,A,D]
    let i : PTm (n+1) := var 0
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have ready : Δ ⊢[PRAAx] lt (entry (sh O) i) (count (sh q)) ⋏
        le (RetainedAxisCenter.centerClock (sh q) (entry (sh O) i) (sh J)) (sh s) :=
      .impE hReady.allOpen.wk hi
    let o := entry (sh O) i
    let u := (sh g)*retainedThreshold (sh q) (sh J)
    have room := le_trans (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u (Common.one_le_two (Γ := Δ)))) hc
    have p := retained_local_block_tail (sh q) o (sh J) (sh s) (sh a) (sh g) (sh S) (sh j) (sh T) (sh K)
      hq ready.andE₁ ready.andE₂ ha hS hk room hj hf
    have l := (value_at (sh q) (sh J) (sh s) (sh a) (sh g) (sh S) (sh j) (sh O) i).eqTrans
      (retained_value_readback (sh q) o (sh J) (sh s) (sh a) (sh g) (sh S) (sh j) (sh K)
        hq ready.andE₁ ready.andE₂ ha hg hS hc (le_trans (mul_le_mul_right _ hj) hf))
    have r := (value_row_at (polynomials (sh q) (sh J) (sh s) (sh a) (sh g) (sh K) (sh O) (sh N))
        (radiusPoint (sh j) (sh S)) i).eqTrans
      (GaussianRationalTranslation.evaluate_congr
        (polynomial_at (sh q) (sh J) (sh s) (sh a) (sh g) (sh K) (sh O) (sh N) i hi) (.eqRefl _))
    exact distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _) p
  have result := sum_distance valueBody PrimeRemainderLocalPolynomialFold.valueBody N x y A D
    (pw_one_le hS (succ K)) rows
  exact distance_congr (.eqRefl _) (fold_evaluation C (succ K) N z
    (polynomial_rows_length q J s a g K O N)).eqSymm (.eqRefl _) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedLocalRows
