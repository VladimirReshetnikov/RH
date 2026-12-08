import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleClassSum

/-!
# The head table against the head of the scheduled class sum

`PrimeWindowTowerScheduleClassSum.classSum M e J H N g ρ a j` is the sum over `t = 1, …, X`,
`X = cutoffX M e J N g ρ`, of the sampled von Mangoldt weights on the class one modulo `M^e` at
the vertex `z = centeredVertex J (2^β) H a j`, with the phase clock and the logarithm clock
`p = precision M e J H N g ρ` and the root clock
`cutoffClock X (clockFloorK M e J H N g ρ) p …`.

* `scheduled_root_clock`: that root clock is at least `rawClock p (2^β)`.
* `scheduled_head_agreement`: the sum of the first `m` summands of the scheduled class sum (for
  `m = X` this is `classSum M e J H N g ρ a j` itself) is within

      m·33·B·(count (M^e) + 1) / 2^p

  of the value at `z` of `plusTable (M^e) p jm d c m`, the table of
  `PrimeWindowTowerHeadTable` with the pole `c = centeredVertex J one zero one zero`.

The hypotheses are: the vertex is within `1/N` of the pole (`withinAxis`, `N ≥ 1`), `m ≤ 2^B`,
and the two inequalities for the mesh `jm` of the rational logarithms and for the degree `d`,

    meshPrecisionAtRadius p B 1 ≤ jm,    p + B·(outer 1 - 1) ≤ 2·⌊(d + 1)/5⌋.

No condition on the real part of the vertex is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedAxisGridDistance (withinAxis)
open RetainedVaryingEulerCutoffClock (clock_accepts_floor cutoffClock)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeWindowTowerHeadAgreement (head_agreement_at_vertex rowError)
open PrimeWindowTowerHeadTable (plusTable)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerScheduleClassSum (beta characterC clockFloorK cutoffX precision step)
open PrincipalWeightedRowBudget (outer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The scheduled root clock.** -/
theorem scheduled_root_clock (M e J H N g ρ a j : PTm n) :
    Γ ⊢[PRAAx] le (rawClock (precision M e J H N g ρ) (unit (beta M e J N g ρ)))
      (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) a
        (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ))) := by
  let p := precision M e J H N g ρ
  let b := unit (beta M e J N g ρ)
  let D := step M e J N g ρ
  have inner : Γ ⊢[PRAAx] le (rawClock p b)
      (PrimeRemainderRealWeightStep.weightFloor p b D) :=
    le_trans (le_add_right (rawClock p b) (rawClock p D)) (le_add_right _ (rawClock p (b*D)))
  have floor : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D)
      (clockFloorK M e J H N g ρ) := le_add_left _ _
  exact le_trans inner (le_trans floor (clock_accepts_floor _ _ _ _ _ _ _ _))

/-- **The head of the scheduled class sum against the table.** -/
theorem scheduled_head_agreement (M e J H N g ρ a j jm d B m : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j N)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (precision M e J H N g ρ) B one) jm)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (h : Γ ⊢[PRAAx] le (precision M e J H N g ρ+B*monus (outer one) one)
      (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (progressionBody weightBody) m
        (parameters (pw M e) (characterC M e J H N g ρ)
          (weightData (precision M e J H N g ρ)
            (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ)
              (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j
              (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))
            (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j
            (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))))
      (evaluate
        (plusTable (pw M e) (precision M e J H N g ρ) jm d (centeredVertex J one zero one zero) m)
        (centeredVertex J (unit (beta M e J N g ρ)) H a j))
      (m*rowError (pw M e) B) (unit (precision M e J H N g ρ)) :=
  head_agreement_at_vertex (pw M e) (characterC M e J H N g ρ) (precision M e J H N g ρ)
    (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) a
      (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ)))
    (precision M e J H N g ρ) J (unit (beta M e J N g ρ)) H a j N jm d B m
    (unit_positive _) hN near (scheduled_root_clock M e J H N g ρ a j) hnew hm h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadSchedule
