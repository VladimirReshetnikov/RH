import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledQuotient

/-! At a fixed original right vertex the prescribed principal Horner derivatives are cofinal. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightStageDerivativeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRootLogDerivative (derivative_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalPoleContourGuards (pole)
open PrincipalRightRawDifference (adjacentQuotient adjacent_increment)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator scheduled_adjacent_derivative_error
  scheduled_derivative_bounded)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap three_le_eight_anchor)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (later_at_query queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem vertex_canonical (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (centeredVertex J S H i j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

private theorem admitted (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le (two*S) i) (hi' : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H i j) (innerNumerator J) (num 8) :=
  centered_vertex_three_eighths_gap J S H i j hS (by ipra_le 2 * sl hi + 3 * 𝔞 S) hi' (by ipra_le sl hj) hH

private theorem report_radius (J z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8)) :
    Γ ⊢[PRAAx] bounded z (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) := by
  have ei := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  have ep : Γ ⊢[PRAAx] num 128*anchor J ≐ two+RetainedTaylorDegreeBudget.innerNumerator J :=
    (congrMul (pw_numeral 2 7).eqSymm (.eqRefl _)).eqTrans
      ((RetainedTaylorDegreeBudget.radius_numerators J).andE₂.andE₂.eqTrans
        (by dsimp only [RetainedTaylorDegreeBudget.outerNumerator]; ipra_ring))
  have ep' := natEq ep
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 7)) (Common.one_le_succ (num 127))
    (by dsimp only [innerNumerator]; ipra_le 368 with 128 * ei - 8 * ep') hz

private theorem later_vertex_values (q J s S H i j k l : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le (two*S) i)
    (hz : Γ ⊢[PRAAx] bounded (centeredVertex J S H i j) (innerNumerator J) (num 8))
    (hk : Γ ⊢[PRAAx] le (queryStage q J s i j (S*H)) k)
    (hl : Γ ⊢[PRAAx] le (queryStage q J s i j (S*H)) l) :
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J l) z) two (unit s) := by
  intro z
  have xy : Γ ⊢[PRAAx] centeredQuery J i S j (S*H) S ≐ z := query_eq_vertex J S H i j hS
  have hbox := bound_congr xy.eqSymm (.eqRefl _) (.eqRefl _) (report_radius J z hz)
  have ab : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le 32 * sl hi + 63 * 𝔞 S
  have hU := unit_positive (Γ := Γ) s
  have model (r : PTm n) := evaluate_congr (scheduled_table_at (Γ := Γ) q J r) xy
  exact distance_congr (model k) (model l) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU
      (later_at_query q J s i S j (S*H) S k hq hS hS ab hbox hk)
      (distance_symmetric _ _ _ _ hU (later_at_query q J s i S j (S*H) S l hq hS hS ab hbox hl)))

/-- Both numerator samples in the finite difference use late original Taylor stages. -/
def pairStage (q J s S H j : PTm n) : PTm n :=
  maximum (queryStage q J s (two*S) j (S*H)) (queryStage q J s (succ (two*S)) j (S*H))

private theorem compare_at_mesh (q J s S H j k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (pairStage q J s S H j) k)
    (hl : Γ ⊢[PRAAx] le (pairStage q J s S H j) l) :
    let z := centeredVertex J S H (two*S) j
    let V := derivativeCap q J*outerNumerator J
    let U := unit s
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate (source q J k) z)
      (GaussianRationalHornerDerivative.evaluate (source q J l) z)
      (V*U+num 4*S*S+V*U) (S*U) := by
  intro z V U
  let i := two*S; let w := centeredVertex J S H (succ i) j
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hi : Γ ⊢[PRAAx] le (succ i) (num 4*S) := by dsimp only [i]; ipra_le 2 * sl hS + 1
  have hz := admitted J S H i j hS (le_refl i) (le_trans (le_succ_self i) hi) hj hH
  have hw := admitted J S H (succ i) j hS (le_succ_self i) hi hj hH
  have err (r : PTm n) := scheduled_adjacent_derivative_error q J r z w S hq hS hz hw
    (vertex_canonical J S H i j hS) (vertex_canonical J S H (succ i) j hS) (adjacent_increment J S H i j hS)
  have middle : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (evaluate (source q J k) z) (evaluate (source q J k) w) S)
      (adjacentQuotient (evaluate (source q J l) z) (evaluate (source q J l) w) S) (num 4*S*S) (S*U) :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (show Γ ⊢[PRAAx] (S*(two+two))*S ≐ num 4*S*S by ipra_ring) (mul_comm U S)
      (distance_radius_scale hU hS (distance_mul_left_one hU (radius_bounded S one (le_refl one))
        (distance_difference_same _ _ _ _ two two U hU
          (later_vertex_values q J s S H (succ i) j k l hq hS (le_succ_self i) hw
            (le_trans (maximum_right _ _) hk) (le_trans (maximum_right _ _) hl))
          (later_vertex_values q J s S H i j k l hq hS (le_refl i) hz
            (le_trans (maximum_left _ _) hk) (le_trans (maximum_left _ _) hl)))))
  have commonDen := positive_product S U hS hU
  exact distance_triangle_same _ _ _ (V*U+num 4*S*S) (V*U) (S*U) commonDen
    (distance_triangle_same _ _ _ (V*U) (num 4*S*S) (S*U) commonDen
      (distance_radius_scale hS hU (distance_symmetric _ _ _ _ hS (err k))) middle)
    (distance_radius_scale hS hU (err l))

private def derivativeWeight (q J : PTm n) : PTm n := derivativeCap q J*outerNumerator J

def meshFactor (q J r : PTm n) : PTm n := unit (r+binaryLength (derivativeWeight q J)+two)
def valuePrecision (r T : PTm n) : PTm n := r+binaryLength (num 4*T)+one

/-- A common late-stage threshold at the fixed original right vertex. -/
def derivativeStage (q J r S H j : PTm n) : PTm n :=
  let F := meshFactor q J r
  let T := S*F
  pairStage q J (valuePrecision r T) T H (j*F)

private theorem reserve (A r c : PTm n) :
    Γ ⊢[PRAAx] le (A*unit r*unit c) (unit (r+binaryLength A+c)) := by
  have hbl : Γ ⊢[PRAAx] le A (unit (binaryLength A)) := (binary_length_correct A).andE₁
  have e1 : Γ ⊢[PRAAx] unit (r+binaryLength A+c) ≐ unit (r+binaryLength A)*unit c := pw_add two _ c
  have e2 : Γ ⊢[PRAAx] unit (r+binaryLength A) ≐ unit r*unit (binaryLength A) := pw_add two r _
  have h1 := natEq e1; have h2 := natEq e2
  ipra_le 𝔞 (unit r)*𝔞 (unit c)*sl hbl with -(h1 + 𝔞 (unit c)*h2)

/-- The mesh is refined through the exact same original vertex.
At any two sufficiently late original Taylor stages the literal
derivatives there agree within the requested dyadic precision. -/
theorem later_derivatives_at_vertex (q J r S H j k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (derivativeStage q J r S H j) k)
    (hl : Γ ⊢[PRAAx] le (derivativeStage q J r S H j) l) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate (source q J k) z)
      (GaussianRationalHornerDerivative.evaluate (source q J l) z) one (unit r) := by
  intro z
  let F := meshFactor q J r; let T := S*F; let p := valuePrecision r T
  let U := unit p; let V := derivativeWeight q J
  have hF : Γ ⊢[PRAAx] le one F := unit_positive _
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hS hF
  have hj' : Γ ⊢[PRAAx] le (j*F) (two*(T*H)) := by dsimp only [T]; ipra_le 𝔞 F * sl hj
  have e : Γ ⊢[PRAAx] z ≐ centeredVertex J T H (two*T) (j*F) := by
    refine (centered_vertex_scale J S H (two*S) j F hS hF).eqTrans ?_
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl T,.eqRefl H,by dsimp only [T]; ipra_ring,.eqRefl _]
  have mesh : Γ ⊢[PRAAx] le (num 4*V*unit r) T := by
    have hr : Γ ⊢[PRAAx] le (V*unit r*unit two) F := reserve V r two
    have e4 : Γ ⊢[PRAAx] unit two ≐ num 4 := pw_numeral 2 2
    have h4 := natEq e4
    dsimp only [T]
    ipra_le sl hS * 𝔞 F + sl hr with -𝔞 V * 𝔞 (unit r) * h4
  have values : Γ ⊢[PRAAx] le (num 8*T*unit r) U := by
    have hr : Γ ⊢[PRAAx] le ((num 4*T)*unit r*unit one) U := reserve (num 4*T) r one
    have e2 : Γ ⊢[PRAAx] unit one ≐ two := pw_one two
    have h2 := natEq e2
    ipra_le sl hr with -4 * 𝔞 T * 𝔞 (unit r) * h2
  exact distance_radius_mono _ _ _ _ _ _ (positive_product T U hT (unit_positive p)) (unit_positive r)
    (Common.mul_cancel_le Common.one_le_two
      (show Γ ⊢[PRAAx] le (two*((V*U+num 4*T*T+V*U)*unit r)) (two*(one*(T*U))) by
        ipra_le 𝔞 U * sl mesh + 𝔞 T * sl values))
    (distance_congr (derivative_congr (.eqRefl _) e.eqSymm) (derivative_congr (.eqRefl _) e.eqSymm)
      (.eqRefl _) (.eqRefl _) (compare_at_mesh q J p T H (j*F) k l hq hT hj' hH hk hl))

private def quotientRetimingCost (q J : PTm n) : PTm n :=
  num 8+derivativeCap q J*(num 8*num 8*two)

def quotientStage (q J r S H j : PTm n) : PTm n :=
  let p := r+binaryLength (quotientRetimingCost q J)
  maximum (derivativeStage q J p S H j) (queryStage q J p (two*S) j (S*H))

/-- The same pole-corrected scheduled quotient at a fixed right vertex
is cofinal through the prescribed stages, with the original denominator
margins discharged at both report resolutions. -/
theorem later_quotients_at_vertex (q J r S H j L L' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hL' : Γ ⊢[PRAAx] le (num 8) L')
    (hk : Γ ⊢[PRAAx] le (quotientStage q J r S H j) (succ (reportSplitStage q J L)))
    (hl : Γ ⊢[PRAAx] le (quotientStage q J r S H j) (succ (reportSplitStage q J L'))) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (scheduledPrincipalRow q J L' z)
      one (unit r) := by
  intro z
  let i := two*S; let k := succ (reportSplitStage q J L); let l := succ (reportSplitStage q J L')
  let K := quotientRetimingCost q J; let p := r+binaryLength K; let U := unit p
  let d := reciprocal (qsub z (pole J))
  have hi : Γ ⊢[PRAAx] le i (num 4*S) := by dsimp only [i]; ipra_le 2 * 𝔞 S
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hz := admitted J S H i j hS (le_refl i) hi hj hH
  have ratio := quotient_distance _ _ _ _ one two (num 8) (num 8) (derivativeCap q J) U h8 h8 hU
    (strip_evaluator_data q J L S H i j hq hL hS (le_refl i) hi hj hH).andE₂.andE₂.andE₁
    (strip_evaluator_data q J L' S H i j hq hL' hS (le_refl i) hi hj hH).andE₂.andE₂.andE₁
    (scheduled_derivative_bounded q J l z hq hz)
    (later_derivatives_at_vertex q J p S H j k l hq hS hj hH
      (le_trans (maximum_left _ _) hk) (le_trans (maximum_left _ _) hl))
    (later_vertex_values q J p S H i j k l hq hS (le_refl i) hz
      (le_trans (maximum_right _ _) hk) (le_trans (maximum_right _ _) hl))
  have hbl : Γ ⊢[PRAAx] le K (unit (binaryLength K)) := (binary_length_correct K).andE₁
  have e : Γ ⊢[PRAAx] U ≐ unit r*unit (binaryLength K) := pw_add two r _
  have he := natEq e
  exact distance_radius_mono _ _ K U one (unit r) hU (unit_positive r)
    (by ipra_le 𝔞 (unit r)*sl hbl with -he)
    (distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [K,quotientRetimingCost]; ipra_ring) (.eqRefl _)
      (distance_difference_same _ d _ d _ zero U hU ratio (distance_refl_zero d U hU)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightStageDerivativeComparison
