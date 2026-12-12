import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialStages

/-! Pay for the real projection of the actual determinant anchor. Only a
fixed additive stage allowance is needed. The late Taylor and Euler stages
are internal to the proof, so they do not enlarge the lists of roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_rescale unit_monotone)
open GaussianGammaRealValues (projection)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open KappaLinkBound (kappaCap)
open PrimeRemainderCenterName (source)
open PrimeRemainderEulerMeanAlignment (principalReport)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeRemainderSignedLocalMean (mean_factor_bound)
open PrimeRemainderTaylorMeanAlignment (observation windowClock)
open RationalGaussianEmbedding (axis)
open ReferenceModelAlgebra (logMean)
open RetainedCharacterCardinality (augmented_count_eq_totient)
open RetainedTaylorEvaluationName (clock)
open RHContourAnchorPrincipal (extra)
open RHContourAnchorRetained (collar)
open RHContourAnchorSum (guards error total)
open RHContourInitialStages (stage)
open RHContourMellinModel (normalizer regular)
open RHContourRealAnchor (minimum value)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (q d J : PTm n) := error q d J+(num 8+error q d J)
def scale (q d J : PTm n) := collar q J+collar (q*d) J+collarScale q J

/-- Independent of the clock, both split stages and the mesh. -/
def padding (q d J : PTm n) :=
  minimum q d J+binaryLength (two*(num 8*q))+extra q J+num 546+
    two*(binaryLength (charge q d J)+binaryLength (scale q d J))

theorem compare (q d J k u l v h r : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (g : Γ ⊢[PRAAx] guards q d J k u l v h r)
    (len : Γ ⊢[PRAAx] reportLength u ≐ unit k) :
    Γ ⊢[PRAAx] distanceBounded (observation l v q d J (unit h) one)
      (value q d J k) (error q d J) (unit r) := by
  let R := regular q J k (reportLength u)
  let S := twistedRoots q d J k
  let z := polePoint J
  have pos := unit_positive (Γ := Γ) r
  have hf : Γ ⊢[PRAAx] naturalPoint (phi q) ≐ normalizer q := by
    unfold normalizer
    ipra_congr (naturalPoint (var 0) : PTm 1) with [(augmented_count_eq_totient q src.andE₁).eqSymm]
  have eq : Γ ⊢[PRAAx] logMean (naturalPoint (phi q)) (rootSum R (length R) z) (rootSum S (length S) z) ≐
      value q d J k := by
    refine .eqTrans ?_ (RHContourRealAnchor.read q d J k u len)
    ipra_congr (logMean (var 0) (var 1) (var 2) : PTm 3) with [hf,.eqRefl _,.eqRefl _]
      using [ReferenceModelAlgebra.subst_logMean]
  exact distance_congr (qmul_commutative _ _) ((qmul_commutative _ _).eqTrans eq) (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one pos (mean_factor_bound q src.andE₁)
      (difference_distance _ _ qone qone (error q d J) zero _ pos
        (total q d J k u l v h r src g) (distance_refl_zero qone _ pos)))

/-- An arbitrary early split stage above the affine floor suffices. -/
theorem projection_error (q d J k m : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (late : Γ ⊢[PRAAx] le (padding q d J+two*m) k) :
    Γ ⊢[PRAAx] distanceBounded (projection (value q d J k)) (value q d J k) one (unit m) := by
  let r := m+binaryLength (charge q d J)
  let h := r+binaryLength (scale q d J)
  let b := unit h
  let l := succ k+windowClock r q d J b one
  let u := monus k (num 3)
  let v := reportStage q J u+principalReport r q J b one
  have small : Γ ⊢[PRAAx] le (num 3) k := by ipra_le! with [late] using [padding]
  have split : Γ ⊢[PRAAx] k ≐ u+num 3 := (eq_add_of_le small).eqTrans (add_comm _ _)
  have len : Γ ⊢[PRAAx] reportLength u ≐ unit k := congrAp2 powF split.eqSymm (.eqRefl _)
  have raw : Γ ⊢[PRAAx] le (scale q d J) b :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))
  have conf : Γ ⊢[PRAAx] le (collarScale q J) b := le_trans (le_add_left _ _) raw
  have base : Γ ⊢[PRAAx] le (minimum q d J) k := by ipra_le! with [late] using [padding]
  have pay : Γ ⊢[PRAAx] le (binaryLength (two*(num 8*q))) u := by
    ipra_le! with [late,split] using [padding]
  have g : Γ ⊢[PRAAx] guards q d J k u l v h r := by
    unfold guards
    refine .andI ?_ (.andI ?_ (.andI conf (.andI ?_ (.andI ?_ (.andI ?_
      (.andI (le_add_right _ _) (.andI ?_ (.andI ?_ (.andI (le_add_right _ _) (le_add_right _ _))))))))))
    · exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _) raw)
    · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) raw)
    · ipra_le! with [base] using [minimum]
    · ipra_le! with [base] using [minimum]
    · ipra_le! with [late] using [clock,h,r,padding]
    · exact le_trans (binary_length_correct _).andE₁ (unit_monotone pay)
    · ipra_le! with [late,split] using [h,r,padding]
  have z := RHContourAnchorEuler.near r q d J b l v src (unit_positive h) conf
    (le_add_left _ _) (le_add_left _ _)
  have pos := unit_positive (Γ := Γ) r
  exact dyadic_rescale (binary_length_correct (charge q d J)).andE₁ (le_refl _)
    (RHContourAnchorEuler.transfer pos (distance_symmetric _ _ _ _ pos
      (compare q d J k u l v h r src g len)) z)

/-- The same real stage that supplies the initial model supplies a real
coefficient with a static norm cap and the requested dyadic accuracy. -/
theorem paid (q d J t m : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (ht : Γ ⊢[PRAAx] le (padding q d J) t) :
    let a := value q d J (stage q d J t m)
    Γ ⊢[PRAAx] axis (projection a) ⋏ bounded (projection a) (kappaCap q d J) one ⋏
      distanceBounded (projection a) a one (unit m) := by
  intro a
  have late : Γ ⊢[PRAAx] le (padding q d J+two*m) (stage q d J t m) := by
    have e := RHContourQueryStages.linear (Γ := Γ) q d J zero m
    ipra_rw [zero_add] at e
    unfold stage
    ipra_rw [e]
    ipra_le! with [ht]
  have real := RHContourRealAnchor.real q d J (stage q d J t m) src
    (by ipra_le! with [late] using [padding])
  exact .andI real.andE₁ (.andI real.andE₂ (projection_error q d J _ m src late))

#print axioms compare
#print axioms projection_error
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorPayment
