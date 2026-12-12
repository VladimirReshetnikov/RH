import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourUpperAnchor

/-! Compare the finite determinant anchor with the centre used by
the prime remainder. The actual and auxiliary splits are compared
against the same secant observation. Only the auxiliary split has
to pay for the full observation clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorCenter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_rescale unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open KappaLinkCentre (linkError kappa_link_model)
open KappaLinkCofinal (linkClock splitStageOf clock_split)
open PrimeRemainderCenterCofinality (centerClock centers_at_precision)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderPrincipalLogDerivative (quotientClock reportLength reportStage)
open PrimeRemainderTaylorMeanAlignment (observation)
open PrimeRemainderTwistOrdinal (table)
open RetainedTaylorEvaluationName (clock)
open RHContourAnchorPayment (padding charge scale)
open RHContourAnchorSum (guards error)
open RHContourInitialStages (stage)
open RHContourRealAnchor (minimum value)
open RHContourRealModelReference (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_secant (q d J m k u l v : PTm n)
    (src : Γ ⊢[PRAAx] source q d)
    (late : Γ ⊢[PRAAx] le (padding q d J+two*m) k)
    (split : Γ ⊢[PRAAx] k ≐ u+num 3)
    (hl : Γ ⊢[PRAAx] le (succ k) l) (hv : Γ ⊢[PRAAx] le (reportStage q J u) v) :
    let r := m+binaryLength (charge q d J)
    let h := r+binaryLength (scale q d J)
    Γ ⊢[PRAAx] distanceBounded (observation l v q d J (unit h) one)
      (value q d J k) (error q d J) (unit r) := by
  intro r h
  have raw : Γ ⊢[PRAAx] le (scale q d J) (unit h) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))
  have base : Γ ⊢[PRAAx] le (minimum q d J) k := by ipra_le! with [late] using [padding]
  have pay : Γ ⊢[PRAAx] le (binaryLength (two*(num 8*q))) u := by
    ipra_le! with [late,split] using [padding]
  have g : Γ ⊢[PRAAx] guards q d J k u l v h r := by
    unfold guards
    ipra_split!
    · exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _) raw)
    · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) raw)
    · exact le_trans (le_add_left _ _) raw
    · ipra_le! with [base] using [minimum]
    · ipra_le! with [base] using [minimum]
    · ipra_le! with [late] using [clock,h,r,padding]
    · exact hl
    · exact le_trans (binary_length_correct _).andE₁ (unit_monotone pay)
    · ipra_le! with [late,split] using [h,r,padding]
    · exact hv
    · exact le_add_right _ _
  exact RHContourAnchorPayment.compare q d J k u l v h r src g
    (congrAp2 powF split.eqSymm (.eqRefl _))

theorem common (q d J m k k' : PTm n)
    (src : Γ ⊢[PRAAx] source q d)
    (hk : Γ ⊢[PRAAx] le (padding q d J+two*m) k)
    (hk' : Γ ⊢[PRAAx] le (padding q d J+two*m) k') :
    Γ ⊢[PRAAx] distanceBounded (value q d J k) (value q d J k') one (unit m) := by
  let u := monus k (num 3)
  let u' := monus k' (num 3)
  let l := succ k+succ k'
  let v := reportStage q J u+reportStage q J u'
  have split : Γ ⊢[PRAAx] k ≐ u+num 3 :=
    (eq_add_of_le (by ipra_le! with [hk] using [padding])).eqTrans (add_comm _ _)
  have split' : Γ ⊢[PRAAx] k' ≐ u'+num 3 :=
    (eq_add_of_le (by ipra_le! with [hk'] using [padding])).eqTrans (add_comm _ _)
  have x := same_secant q d J m k u l v src hk split (le_add_right _ _) (le_add_right _ _)
  have y := same_secant q d J m k' u' l v src hk' split' (le_add_left _ _) (le_add_left _ _)
  have pos := unit_positive (Γ := Γ) (m+binaryLength (charge q d J))
  have pay : Γ ⊢[PRAAx] le (error q d J+error q d J) (unit (binaryLength (charge q d J))) :=
    le_trans (by ipra_le! using [charge]) (binary_length_correct _).andE₁
  exact dyadic_rescale pay (le_refl _) (distance_triangle_same _ _ _ _ _ _ pos
    (distance_symmetric _ _ _ _ pos x) y)

private theorem against_late (q d J m k s : PTm n)
    (src : Γ ⊢[PRAAx] source q d)
    (hk : Γ ⊢[PRAAx] le (padding q d J+two*m) k)
    (hs : Γ ⊢[PRAAx] le (m+binaryLength (linkError q d J)+num 4) s) :
    Γ ⊢[PRAAx] distanceBounded (value q d J k) (center s q d J (table q d)) (one+one) (unit m) := by
  let p := m+binaryLength (linkError q d J)
  let w := linkClock p q J+linkClock p (q*d) J+quotientClock s q J+
    binaryLength (two*(num 8*q))+(padding q d J+two*m)
  let k' := splitStageOf w
  let u := w+num 539
  have late : Γ ⊢[PRAAx] le (padding q d J+two*m) k' :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have split : Γ ⊢[PRAAx] u+num 3 ≐ k' := by unfold u k' splitStageOf; ipra_ring
  have len : Γ ⊢[PRAAx] reportLength u ≐ unit k' := congrAp2 powF split (.eqRefl _)
  have pay : Γ ⊢[PRAAx] le (binaryLength (two*(num 8*q))) u := by ipra_le! using [u,w]
  have raw := kappa_link_model p s w k' u p q d J src.andE₁ src.andE₂.andE₁
    src.andE₂.andE₂.andE₁ src.andE₂.andE₂.andE₂ hs (by ipra_le! using [w])
    (by ipra_le! using [w]) (clock_split w) (by ipra_le! using [u,w])
    (le_trans (binary_length_correct _).andE₁ (unit_monotone pay)) (le_refl _)
  have change : Γ ⊢[PRAAx] anchor (RHContourMellinModel.normalizer q) (WeightedContourRH.chartOrigin J)
      (RHContourMellinModel.regular q J k' (reportLength u)) (FarRightSums.twistedRoots q d J k') ≐
      value q d J k' := by
    unfold value
    ipra_rw [len]
  have near := dyadic_rescale (binary_length_correct (linkError q d J)).andE₁ (le_refl p)
    (distance_congr (.eqRefl _) change (.eqRefl _) (.eqRefl _) raw)
  have pos := unit_positive (Γ := Γ) m
  exact distance_triangle_same _ _ _ _ _ _ pos (common q d J m k k' src hk late)
    (distance_symmetric _ _ _ _ pos near)

def index (q d J m s : PTm n) := s+(m+num 6+binaryLength (linkError q d J)+num 4)

theorem compare (q d J t m r s : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (ht : Γ ⊢[PRAAx] le (padding q d J) t)
    (hs : Γ ⊢[PRAAx] le (centerClock r q J) s) :
    let a := value q d J (stage q d J t m)
    let z := center (index q d J m s) q d J (table q d)
    Γ ⊢[PRAAx] distanceBounded a z one (unit (m+num 5)) ⋏
      distanceBounded z (center s q d J (table q d)) one (unit r) := by
  intro a z
  have late : Γ ⊢[PRAAx] le (padding q d J+two*(m+num 6)) (stage q d J t m) := by
    have e := RHContourQueryStages.linear (Γ := Γ) q d J zero m
    ipra_rw [zero_add] at e
    unfold stage
    ipra_rw [e]
    ipra_le! with [ht] using [RHContourQueryStages.budget]
  have h := against_late q d J (m+num 6) _ (index q d J m s) src late (le_add_left _ _)
  have twoUnits : Γ ⊢[PRAAx] le (one+one) (unit one) :=
    le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow one)
  exact .andI (dyadic_rescale twoUnits (by ipra_le!) h)
    (centers_at_precision _ _ _ _ _ _ src.andE₁ src.andE₂.andE₁ src.andE₂.andE₂.andE₁
      src.andE₂.andE₂.andE₂ (le_trans hs (le_add_right _ _)) hs)

#print axioms common
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorCenter
