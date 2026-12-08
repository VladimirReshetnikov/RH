import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerNewmanFunction

/-!
# The class sum near one with an explicit parameter schedule

`PrimeWindowTowerPrincipalClassSum.class_sum_through_log_derivatives` compares, at a vertex of a
dyadic mesh near `1`, the von Mangoldt sum over the class one modulo `M^e` with the sum of the
logarithmic derivatives of all characters. It has about fifty hypotheses that are inequalities
between its parameters. Here every parameter is an explicit term in

    the base `M`, the level `e`, the chart `J`, the height `H` of the mesh, the denominator `N` of
    the radius of the disk, the gap `g`, and one accuracy `ρ`,

and every one of those inequalities is derived.

The terms: `sigma` (`σ`), `payment` (`w = r`), `eulerScale` (`E`), `beta` (the mesh is
`1/2^β`), `exponent` (`t`; the cutoff is `cutoffX = 2^(t·g)`), `cap` (`B` and the number of
steps), `step` (`D`), `valueV` (`v`), `columnS` (`s`), `principalStage` (`u`), `precision` (`p`),
`clockFloorK` (the floor of the weight clock), `characterC` (`c`), `tableStage` (`k`).

* `class_sum_scheduled`: the comparison with the error of the original statement at these terms.
* `error_core`, `scheduled_error`: that error is at most `5/2^ρ`.
* `class_sum_within`: `|characterSum + principalModel - class sum| ≤ 5/2^ρ`.
* `newman_function_within`: the function of Newman's method is within `5/2^ρ` of the displacement
  from the pole times the class sum.

The remaining hypotheses are: `2 ≤ M`, `4 ∣ M`, `2 ≤ e`, `M^e ≤ N^A`, the threshold
`towerThreshold M A J ≤ N` (a term in `M`, `A` and the chart only), `1 ≤ g`, `H ≤ 8`, and the
conditions on the vertex `(a, j)`: it is a vertex of the mesh with `b < a ≤ 3·b`, `j < 2·b·H`,
with gap `g`, inside the disk of radius `1/N` and outside the disk of radius `1/G` about `1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono_den unit unit_positive)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeRemainderComplexFiniteEuler (weightData weightBody)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrincipalRightUniformDerivative (derivativeCap)
open PrincipalRightVaryingMomentProduct (phaseClock)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (characterClock)
open RetainedAxisGridDistance (distance_to_axis withinAxis)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator)
open PrimeWindowTowerCharactersSum (characterSum)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerIncrementEulerHead (clockFloor)
open PrimeWindowTowerIncrementMesh (meshPrecision)
open PrimeWindowTowerNewmanFunction (newmanFunction scaled_sum_against_newman_function)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerPrincipalClassSum (class_sum_through_log_derivatives)
open PrimeWindowTowerPrincipalColumn (displacement_lower outsideAxis principalModel)
open PrimeWindowTowerScheduleTerms
open PrimeWindowTowerScheduleUniform

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The schedule -/

/-- The precision `σ`. -/
def sigma (M e J N ρ : PTm n) : PTm n := accuracy (pw M e) J N ρ

/-- The mesh exponent `β`: the mesh is `1/2^β`. -/
def beta (M e J N g ρ : PTm n) : PTm n := meshExponent (pw M e) J g (sigma M e J N ρ)

/-- The binary length of the mesh error of the principal table. -/
def mu (M J : PTm n) : PTm n := binaryLength (meshError M J)

/-- The binary logarithm `τ` of the cutoff exponent. -/
def tau (M e J N g ρ : PTm n) : PTm n :=
  cutoffLog
    (cutoffFloor (sigma M e J N ρ) (unit (beta M e J N g ρ)) g (eulerScale (pw M e) N ρ)
      (payment M J ρ))
    g (payment M J ρ) (mu M J)

/-- The cutoff exponent `t = 2^τ`. -/
def exponent (M e J N g ρ : PTm n) : PTm n := unit (tau M e J N g ρ)

/-- The cutoff `X = 2^(t·g)` of the class sum. -/
def cutoffX (M e J N g ρ : PTm n) : PTm n := cutoff g (exponent M e J N g ρ)

/-- The exponent `B = t·g` with `X = 2^B`; also the number of steps of the principal prefix. -/
def cap (M e J N g ρ : PTm n) : PTm n := exponent M e J N g ρ*g

/-- The binary logarithm `δ` of the denominator of the forward step. -/
def delta (M e J N g ρ : PTm n) : PTm n := stepLog (tau M e J N g ρ) g (payment M J ρ) (mu M J)

/-- The denominator `D = 2^δ` of the forward step. -/
def step (M e J N g ρ : PTm n) : PTm n := unit (delta M e J N g ρ)

/-- The precision `v` of the values of the principal table. -/
def valueV (M e J N g ρ : PTm n) : PTm n := valuePrecision (delta M e J N g ρ) (payment M J ρ)

/-- The precision `s` of the character columns. -/
def columnS (M e J N g ρ : PTm n) : PTm n :=
  ρ+binaryLength (cutoffX M e J N g ρ*(cap M e J N g ρ*num 3))

/-- The stage parameter `u` of the principal table: the table is at the stage
`reportStage M J u`. -/
def principalStage (M e J H N g ρ : PTm n) : PTm n :=
  stageBound M J (valueV M e J N g ρ) (unit (beta M e J N g ρ)) H (step M e J N g ρ)

/-- The precision that pays the row errors of the Euler comparison. -/
def eulerPay (M e J N g ρ : PTm n) : PTm n :=
  ρ+binaryLength (count (pw M e)*(two*N)*(cutoffX M e J N g ρ*
    (succ (cutoffX M e J N g ρ)*
        (binaryLength (cutoffX M e J N g ρ)*ChangedLevelPrimeFactor.sampleCost)+
      RetainedVaryingEulerCoefficient.logError (cutoffX M e J N g ρ))))

/-- The precision `p` of the phases and of the logarithms. -/
def precision (M e J H N g ρ : PTm n) : PTm n :=
  clockFloor (sigma M e J N ρ) (meshPrecision (sigma M e J N ρ) (beta M e J N g ρ))
      (unit (beta M e J N g ρ))+
    (beta M e J N g ρ+beta M e J N g ρ)+num 7+
    phaseBound M J (valueV M e J N g ρ) (unit (beta M e J N g ρ)) H (step M e J N g ρ)
      (cap M e J N g ρ)+
    (num 6+(cap M e J N g ρ+delta M e J N g ρ+payment M J ρ))+
    phaseClock (payment M J ρ) (cutoffX M e J N g ρ)+
    eulerPay M e J N g ρ

/-- The floor of the weight clock. -/
def clockFloorK (M e J H N g ρ : PTm n) : PTm n :=
  clockFloor (sigma M e J N ρ) (meshPrecision (sigma M e J N ρ) (beta M e J N g ρ))
      (unit (beta M e J N g ρ))+
    weightBound M J (valueV M e J N g ρ) (unit (beta M e J N g ρ)) H (step M e J N g ρ)
      (precision M e J H N g ρ)+
    PrimeRemainderRealWeightStep.weightFloor (precision M e J H N g ρ) (unit (beta M e J N g ρ))
      (step M e J N g ρ)

/-- The clock `c` of the characters. -/
def characterC (M e J H N g ρ : PTm n) : PTm n :=
  characterClock (precision M e J H N g ρ)+
    phasePrecisionFloor (columnPrecision (pw M e) (columnS M e J N g ρ))

/-- The stage `k` of the nonprincipal tables. -/
def tableStage (M e J N g ρ : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.clock (meshPrecision (sigma M e J N ρ) (beta M e J N g ρ))+
    uniformStage M e J (unit (beta M e J N g ρ))

/-- The threshold for the denominator `N` of the radius of the disk. It depends on the base, the
exponent `A` and the chart only. -/
def towerThreshold (M A J : PTm n) : PTm n :=
  guardThreshold M A+collarScale M J+derivativeCap M J*poleDenominator M

/-- The model at a vertex: the sum of the logarithmic derivatives of all characters,
`Σ_o (-V_o'/V_o)(z) + 1/(z-c) - G'(z)/G(z)`, at the scheduled stages. -/
def model (M e J H N g ρ a j : PTm n) : PTm n :=
  qadd
    (characterSum (pw M e) J (tableStage M e J N g ρ)
      (centeredVertex J (unit (beta M e J N g ρ)) H a j))
    (principalModel M J (reportStage M J (principalStage M e J H N g ρ))
      (centeredVertex J (unit (beta M e J N g ρ)) H a j))

/-- The class sum at a vertex: the von Mangoldt sum over the class one modulo `M^e` up to the
cutoff, scaled by the number of characters, at the scheduled clocks. -/
def classSum (M e J H N g ρ a j : PTm n) : PTm n :=
  sum (progressionBody weightBody) (cutoffX M e J N g ρ)
    (parameters (pw M e) (characterC M e J H N g ρ)
      (weightData (precision M e J H N g ρ)
        (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) a
          (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))
        (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
        (unit (beta M e J N g ρ))))

/-- The numerator of the error of `class_sum_through_log_derivatives` with `r = w`. -/
def errorTop (M q J N σ w E p s X B : PTm n) : PTm n :=
  ((num 12*(two*poleDenominator M)+
        derivativeCap M J*((two*poleDenominator M)*poleDenominator M*num 4))*unit w+
      ((two*poleDenominator M)*num 3)*unit w)*((errorDenominator p p E*unit σ)*unit s)+
    ((count q*(((two*N)*errorNumerator X p p E)*unit σ+
        (num 7*(two*N)+RetainedTaylorUniformDerivativeBound.derivativeCap q J*
          ((two*N)*N*num 4))*errorDenominator p p E))*unit s+
      (X*(B*num 3))*(errorDenominator p p E*unit σ))*(unit w*unit w)

/-- The denominator of the error of `class_sum_through_log_derivatives` with `r = w`. -/
def errorBottom (σ w E p s : PTm n) : PTm n :=
  (unit w*unit w)*((errorDenominator p p E*unit σ)*unit s)

/-! ## Summands of the floors -/

private theorem up {x y : PTm n} (z : PTm n) (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le x (y+z) :=
  le_trans h (le_add_right y z)

section Floors

variable (M e J H N g ρ : PTm n)

theorem precision_clock : Γ ⊢[PRAAx] le
    (clockFloor (sigma M e J N ρ) (meshPrecision (sigma M e J N ρ) (beta M e J N g ρ))
      (unit (beta M e J N g ρ))) (precision M e J H N g ρ) :=
  up _ (up _ (up _ (up _ (up _ (le_add_right _ _)))))

theorem precision_mesh : Γ ⊢[PRAAx]
    le (beta M e J N g ρ+beta M e J N g ρ) (precision M e J H N g ρ) :=
  up _ (up _ (up _ (up _ (up _ (le_add_left _ _)))))

theorem precision_seven : Γ ⊢[PRAAx] le (num 7) (precision M e J H N g ρ) :=
  up _ (up _ (up _ (up _ (le_add_left _ _))))

theorem precision_phase : Γ ⊢[PRAAx] le
    (phaseBound M J (valueV M e J N g ρ) (unit (beta M e J N g ρ)) H (step M e J N g ρ)
      (cap M e J N g ρ)) (precision M e J H N g ρ) :=
  up _ (up _ (up _ (le_add_left _ _)))

theorem precision_increment : Γ ⊢[PRAAx] le
    (num 6+(cap M e J N g ρ+delta M e J N g ρ+payment M J ρ)) (precision M e J H N g ρ) :=
  up _ (up _ (le_add_left _ _))

theorem precision_moment : Γ ⊢[PRAAx] le
    (phaseClock (payment M J ρ) (cutoffX M e J N g ρ)) (precision M e J H N g ρ) :=
  up _ (le_add_left _ _)

theorem precision_euler : Γ ⊢[PRAAx] le (eulerPay M e J N g ρ) (precision M e J H N g ρ) :=
  le_add_left _ _

end Floors

/-! ## The comparison at the scheduled terms -/

/-- **The class sum with the explicit schedule.** The error is that of
`class_sum_through_log_derivatives` at the scheduled terms. -/
theorem class_sum_scheduled (M A e J H N g ρ a j G : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g) (hH : Γ ⊢[PRAAx] le H (num 8))
    (ha : Γ ⊢[PRAAx] lt (unit (beta M e J N g ρ)) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*unit (beta M e J N g ρ)))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit (beta M e J N g ρ)*H)))
    (hgap : Γ ⊢[PRAAx] gap g a (unit (beta M e J N g ρ)))
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j N)
    (hG : Γ ⊢[PRAAx] le one G)
    (apart : Γ ⊢[PRAAx] outsideAxis (unit (beta M e J N g ρ)) H a j G) :
    Γ ⊢[PRAAx] distanceBounded (model M e J H N g ρ a j) (classSum M e J H N g ρ a j)
      (errorTop M (pw M e) J N (sigma M e J N ρ) (payment M J ρ) (eulerScale (pw M e) N ρ)
        (precision M e J H N g ρ) (columnS M e J N g ρ) (cutoffX M e J N g ρ)
        (cap M e J N g ρ))
      (errorBottom (sigma M e J N ρ) (payment M J ρ) (eulerScale (pw M e) N ρ)
        (precision M e J H N g ρ) (columnS M e J N g ρ)) := by
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hGuard : Γ ⊢[PRAAx] le (guardThreshold M A) N :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large
  have hCollar : Γ ⊢[PRAAx] le (collarScale M J) N :=
    le_trans (le_trans (le_add_left _ (guardThreshold M A)) (le_add_right _ _)) large
  have hFloor : Γ ⊢[PRAAx]
      le (cutoffFloor (sigma M e J N ρ) (unit (beta M e J N g ρ)) g (eulerScale (pw M e) N ρ)
        (payment M J ρ)) (exponent M e J N g ρ) :=
    floor_le_exponent _ g (payment M J ρ) (mu M J)
  exact class_sum_through_log_derivatives (sigma M e J N ρ) (beta M e J N g ρ)
    (eulerScale (pw M e) N ρ) M A e J (tableStage M e J N g ρ) a g H j
    (characterC M e J H N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) N
    (columnS M e J N g ρ) (cap M e J N g ρ) (principalStage M e J H N g ρ) (cap M e J N g ρ)
    (exponent M e J N g ρ) (step M e J N g ρ) (valueV M e J N g ρ) (payment M J ρ)
    (payment M J ρ) G
    hM h4 he ha h3 hj hH (euler_scale_positive _ _ _) hg (mesh_gap _ _ _ _) hgap
    (cutoff_threshold _ _ g _ (payment M J ρ) _ hg hFloor)
    (cutoff_stage_zero _ _ g (eulerScale (pw M e) N ρ) (payment M J ρ) _ hg hFloor)
    (cutoff_stage_one _ (unit (beta M e J N g ρ)) g (eulerScale (pw M e) N ρ) (payment M J ρ) _
      hg hFloor)
    (le_refl _) (le_add_right _ _) (le_add_left _ _)
    (up _ (le_add_right _ _)) (precision_clock M e J H N g ρ) (precision_mesh M e J H N g ρ)
    (le_add_right _ _) (le_add_left _ _) (mesh_large _ _ _ _) (mesh_taylor _ _ _ _) level hGuard
    near (accuracy_floor _ _ _ _) hG apart hCollar (unit_positive _)
    (precision_seven M e J H N g ρ) (cap_le_step _ _ _ _) (value_precision_le _ _)
    (query_stage_le M J _ _ H _ a j h3 hj) (forward_stage_le M J _ _ H _ a j h3 hj)
    (shell_pay g _ _ (shell_exponent _ g (payment M J ρ) (mu M J)))
    (length_lower M J _ _ hM1) (length_lower M J _ _ hM1)
    (le_trans (phase_floor_le M J _ _ H _ _ a j h3 hj) (precision_phase M e J H N g ρ))
    (le_trans (forward_phase_le M J _ _ H _ _ a j h3 hj) (precision_phase M e J H N g ρ))
    (le_trans (weight_floor_le M J _ _ H _ _ a j h3 hj) (up _ (le_add_left _ _)))
    (le_trans (forward_weight_le M J _ _ H _ _ a j h3 hj) (up _ (le_add_left _ _)))
    (le_add_left _ _) (value_pay _ _)
    (delta_pay _ g (payment M J ρ) (mu M J) _ (precision_increment M e J H N g ρ))
    (log_pay _ g _ (mu M J)) (mesh_pay _ g _ (mu M J) _ (le_unit_length (meshError M J)))
    (pay_floor M J ρ)
    (cutoff_moment (sigma M e J N ρ) _ g (eulerScale (pw M e) N ρ) _ _ hg hFloor)
    (precision_moment M e J H N g ρ)

/-! ## The size of the error -/

/-- **The error of the comparison, abstractly.** With `ED = E·P²` and
`EN = 2·P² + X·(a·P+b·P)·E`, the five payments give `numerator·R ≤ 5·denominator`. -/
theorem error_core (C₁ C₂ W S T R E P c N₂ d X Y a b : PTm n)
    (h₁ : Γ ⊢[PRAAx] le ((C₁+C₂)*R) W)
    (h₂ : Γ ⊢[PRAAx] le ((c*N₂*two)*R) E)
    (h₃ : Γ ⊢[PRAAx] le ((c*N₂*(X*(a+b)))*R) P)
    (h₄ : Γ ⊢[PRAAx] le ((c*d)*R) S)
    (h₅ : Γ ⊢[PRAAx] le (Y*R) T) :
    Γ ⊢[PRAAx] le
      (((C₁*W+C₂*W)*(((E*(P*P))*S)*T)+
          ((c*((N₂*(two*(P*P)+(X*(a*P+b*P))*E))*S+d*(E*(P*P))))*T+
            Y*((E*(P*P))*S))*(W*W))*R)
      (num 5*((W*W)*(((E*(P*P))*S)*T))) := by
  have split : Γ ⊢[PRAAx]
      ((C₁*W+C₂*W)*(((E*(P*P))*S)*T)+
          ((c*((N₂*(two*(P*P)+(X*(a*P+b*P))*E))*S+d*(E*(P*P))))*T+
            Y*((E*(P*P))*S))*(W*W))*R ≐
        ((C₁+C₂)*R)*(W*(((E*(P*P))*S)*T))+((c*N₂*two)*R)*((P*P)*S*T*(W*W))+
          ((c*N₂*(X*(a+b)))*R)*(P*E*S*T*(W*W))+((c*d)*R)*((E*(P*P))*T*(W*W))+
          (Y*R)*(((E*(P*P))*S)*(W*W)) := by ipra_ring
  have total : Γ ⊢[PRAAx]
      W*(W*(((E*(P*P))*S)*T))+E*((P*P)*S*T*(W*W))+P*(P*E*S*T*(W*W))+S*((E*(P*P))*T*(W*W))+
          T*(((E*(P*P))*S)*(W*W)) ≐
        num 5*((W*W)*(((E*(P*P))*S)*T)) := by ipra_ring
  exact le_congr split.eqSymm total
    (Common.add_le_add
      (Common.add_le_add
        (Common.add_le_add
          (Common.add_le_add (mul_le_mul_right _ h₁) (mul_le_mul_right _ h₂))
          (mul_le_mul_right _ h₃))
        (mul_le_mul_right _ h₄))
      (mul_le_mul_right _ h₅))

/-- **The error of the scheduled comparison is at most `5/2^ρ`.** -/
theorem scheduled_error (M e J H N g ρ : PTm n) :
    Γ ⊢[PRAAx] le
      (errorTop M (pw M e) J N (sigma M e J N ρ) (payment M J ρ) (eulerScale (pw M e) N ρ)
        (precision M e J H N g ρ) (columnS M e J N g ρ) (cutoffX M e J N g ρ)
        (cap M e J N g ρ)*unit ρ)
      (num 5*errorBottom (sigma M e J N ρ) (payment M J ρ) (eulerScale (pw M e) N ρ)
        (precision M e J H N g ρ) (columnS M e J N g ρ)) := by
  have h₂ : Γ ⊢[PRAAx]
      le ((count (pw M e)*(two*N)*two)*unit ρ) (eulerScale (pw M e) N ρ) :=
    le_congr (mul_comm _ _) (.eqRefl _) (le_succ_self _)
  have h₃ := le_trans
    (paid (Γ := Γ) (count (pw M e)*(two*N)*(cutoffX M e J N g ρ*
      (succ (cutoffX M e J N g ρ)*
          (binaryLength (cutoffX M e J N g ρ)*ChangedLevelPrimeFactor.sampleCost)+
        RetainedVaryingEulerCoefficient.logError (cutoffX M e J N g ρ)))) ρ)
    (unit_monotone (precision_euler M e J H N g ρ))
  have h₄ : Γ ⊢[PRAAx] le (taylorCost (pw M e) J N*unit ρ) (unit (sigma M e J N ρ)) :=
    le_trans (mul_le_mul_right (unit ρ) (le_add_left _ (num 8*N))) (paid _ ρ)
  exact error_core _ _ (unit (payment M J ρ)) (unit (sigma M e J N ρ))
    (unit (columnS M e J N g ρ)) (unit ρ) (eulerScale (pw M e) N ρ)
    (unit (precision M e J H N g ρ)) (count (pw M e)) (two*N) _ (cutoffX M e J N g ρ)
    (cutoffX M e J N g ρ*(cap M e J N g ρ*num 3)) _ _
    (paid (principalCost M J) ρ) h₂ h₃ h₄ (paid _ ρ)

/-- **The class sum near one within `5/2^ρ`.** At every vertex of the mesh `1/2^β` in the disk
of radius `1/N` about `1`, with gap `g`, the scheduled class sum is within `5/2^ρ` of the
scheduled sum of the logarithmic derivatives of all characters. -/
theorem class_sum_within (M A e J H N g ρ a j G : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g) (hH : Γ ⊢[PRAAx] le H (num 8))
    (ha : Γ ⊢[PRAAx] lt (unit (beta M e J N g ρ)) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*unit (beta M e J N g ρ)))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit (beta M e J N g ρ)*H)))
    (hgap : Γ ⊢[PRAAx] gap g a (unit (beta M e J N g ρ)))
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j N)
    (hG : Γ ⊢[PRAAx] le one G)
    (apart : Γ ⊢[PRAAx] outsideAxis (unit (beta M e J N g ρ)) H a j G) :
    Γ ⊢[PRAAx] distanceBounded (model M e J H N g ρ a j) (classSum M e J H N g ρ a j)
      (num 5) (unit ρ) := by
  have bottom : Γ ⊢[PRAAx] le one
      (errorBottom (sigma M e J N ρ) (payment M J ρ) (eulerScale (pw M e) N ρ)
        (precision M e J H N g ρ) (columnS M e J N g ρ)) :=
    positive_product _ _ (positive_product _ _ (unit_positive _) (unit_positive _))
      (positive_product _ _
        (positive_product _ _
          (positive_product _ _ (euler_scale_positive _ _ _)
            (positive_product _ _ (unit_positive _) (unit_positive _)))
          (unit_positive _))
        (unit_positive _))
  exact distance_radius_mono _ _ _ _ (num 5) (unit ρ) bottom (unit_positive ρ)
    (scheduled_error M e J H N g ρ)
    (class_sum_scheduled M A e J H N g ρ a j G hM h4 he level large hg hH ha h3 hj hgap near hG
      apart)

/-- **The function of Newman's method against the class sum.** Under the same hypotheses the
function of Newman's method at the scheduled stages is within `5/2^ρ` of the displacement
`z - c` from the pole times the scheduled class sum. -/
theorem newman_function_within (M A e J H N g ρ a j G : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g) (hH : Γ ⊢[PRAAx] le H (num 8))
    (ha : Γ ⊢[PRAAx] lt (unit (beta M e J N g ρ)) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*unit (beta M e J N g ρ)))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit (beta M e J N g ρ)*H)))
    (hgap : Γ ⊢[PRAAx] gap g a (unit (beta M e J N g ρ)))
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j N)
    (hG : Γ ⊢[PRAAx] le one G)
    (apart : Γ ⊢[PRAAx] outsideAxis (unit (beta M e J N g ρ)) H a j G) :
    Γ ⊢[PRAAx] distanceBounded
      (newmanFunction M e J (tableStage M e J N g ρ)
        (reportStage M J (principalStage M e J H N g ρ))
        (centeredVertex J (unit (beta M e J N g ρ)) H a j))
      (qmul
        (qsub (centeredVertex J (unit (beta M e J N g ρ)) H a j)
          (centeredVertex J one zero one zero))
        (classSum M e J H N g ρ a j))
      (num 5) (unit ρ) := by
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hCollar : Γ ⊢[PRAAx] le (collarScale M J) N :=
    le_trans (le_trans (le_add_left _ (guardThreshold M A)) (le_add_right _ _)) large
  have hN : Γ ⊢[PRAAx] le one N :=
    le_trans (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hM1) (Common.one_le_succ _)) hCollar
  have hb : Γ ⊢[PRAAx] le one (unit (beta M e J N g ρ)) := unit_positive _
  exact scaled_sum_against_newman_function M e J _ _ _ G _ (num 5) (unit ρ) hG (unit_positive ρ)
    (displacement_lower J _ H a j G hb hG apart)
    (bounded_radius_mono_den (le_refl one) hN (distance_to_axis J _ H a j N hb hN near))
    (class_sum_within M A e J H N g ρ a j G hM h4 he level large hg hH ha h3 hj hgap near hG
      apart)

/-- **The tower form.** The statement `newman_function_within` with the gap `g = N^A`: the only
hypotheses besides those on the vertex are the guards `2 ≤ M`, `4 ∣ M`, `2 ≤ e`, `M^e ≤ N^A`, the
threshold `towerThreshold M A J ≤ N` and `H ≤ 8`. -/
theorem newman_function_within_tower (M A e J H N ρ a j G : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hH : Γ ⊢[PRAAx] le H (num 8))
    (ha : Γ ⊢[PRAAx] lt (unit (beta M e J N (pw N A) ρ)) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*unit (beta M e J N (pw N A) ρ)))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit (beta M e J N (pw N A) ρ)*H)))
    (hgap : Γ ⊢[PRAAx] gap (pw N A) a (unit (beta M e J N (pw N A) ρ)))
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N (pw N A) ρ)) H a j N)
    (hG : Γ ⊢[PRAAx] le one G)
    (apart : Γ ⊢[PRAAx] outsideAxis (unit (beta M e J N (pw N A) ρ)) H a j G) :
    Γ ⊢[PRAAx] distanceBounded
      (newmanFunction M e J (tableStage M e J N (pw N A) ρ)
        (reportStage M J (principalStage M e J H N (pw N A) ρ))
        (centeredVertex J (unit (beta M e J N (pw N A) ρ)) H a j))
      (qmul
        (qsub (centeredVertex J (unit (beta M e J N (pw N A) ρ)) H a j)
          (centeredVertex J one zero one zero))
        (classSum M e J H N (pw N A) ρ a j))
      (num 5) (unit ρ) := by
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hCollar : Γ ⊢[PRAAx] le (collarScale M J) N :=
    le_trans (le_trans (le_add_left _ (guardThreshold M A)) (le_add_right _ _)) large
  have hN : Γ ⊢[PRAAx] le one N :=
    le_trans (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hM1) (Common.one_le_succ _)) hCollar
  exact newman_function_within M A e J H N (pw N A) ρ a j G hM h4 he level large
    (pw_one_le hN A) hH ha h3 hj hgap near hG apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleClassSum
