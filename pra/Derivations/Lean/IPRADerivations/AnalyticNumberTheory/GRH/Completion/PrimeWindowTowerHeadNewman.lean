import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourNewman
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleHalves
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadBound

/-!
# The tower statement from two bounds on the two halves of the circle

`tower_supply_of_half_circle_bounds` is
`PrimeWindowTowerContourNewman.tower_supply_of_newman_bound` with

* the correction table `Hd = headTable qh lh jm dh c mh` of `PrimeWindowTowerHeadTable`, where
  `c = centeredVertex J one zero one zero` is the pole and `qh`, `lh`, `jm`, `dh`, `mh` are
  arbitrary terms (the level, the clock of the weights, the mesh of the logarithms, the degree
  and the number of rows);
* the kernel `Q = kernelTable p l d (circleCutoff p l d Tq)` at the cutoff of
  `PrimeWindowTowerKernelCircle`, for an arbitrary accuracy `Tq`;
* the hypothesis `bound` split by `PrimeWindowTowerKernelCircleHalves.half_circle_cases` into

      `right`:  the bound in the context extended by `Re w ≥ 0`,
      `left`:   the bound in the context extended by `Re w ≤ 0`,

  where `w` is the computed failing sample point and `Re w ≥ 0`, `Re w ≤ 0` are the formulas
  `positive (w + w̄)` and `positive (-(w + w̄))`.

In both hypotheses the bounded quantity is still

    (newmanFunction(z) + (z - c)·headTable(z))·Q(w),     z = c + w/X.

The module does not replace `newmanFunction(z)` by the class sum, and it proves neither bound.

`sample_on_circle`: a sample point satisfies `w·w̄ = 1`, which is the hypothesis `unit` of the
bounds of the kernel in `PrimeWindowTowerKernelCircle`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadNewman

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskDyadicMean (sampleCount sample_row_unit samples)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (qone)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourCorrected (correctedDegree correctedModel)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerContourMeanBound (failingIndex)
open PrimeWindowTowerContourNewman (modelCap tower_supply_of_newman_bound)
open PrimeWindowTowerContourTable (productTable)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerHeadTable (headTable)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCutoff unit_product)
open PrimeWindowTowerKernelCircleHalves (half_circle_cases)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A sample point lies on the unit circle.** -/
theorem sample_on_circle (P D i : PTm n) (hi : Γ ⊢[PRAAx] lt i (sampleCount D)) :
    Γ ⊢[PRAAx] qmul (entry (samples P D one) i) (point (entry (samples P D one) i)) ≐ qone :=
  unit_product _ (sample_row_unit P D one i hi).andE₂

/-- **The tower statement from the bounds on the two halves of the circle.** -/
theorem tower_supply_of_half_circle_bounds (T : PTm 2)
    (A₀ J k u N X qh lh jm dh mh p l d Tq j A : PTm 5)
    (hM : towerContext T ⊢[PRAAx] le two (var 1))
    (h4 : towerContext T ⊢[PRAAx] dvd (two*two) (var 1))
    (he : towerContext T ⊢[PRAAx] le two (var 3))
    (level : towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw N A₀))
    (hN : towerContext T ⊢[PRAAx] le (guardThreshold (var 1) A₀) N)
    (hk : towerContext T ⊢[PRAAx] le (uniformStage (var 1) (var 3) J one) k)
    (hk0 : towerContext T ⊢[PRAAx] le (clock zero) k)
    (hX : towerContext T ⊢[PRAAx]
      le (scheduledRadius (pw (var 1) (var 3)) N+principalRadius (var 1) J) X)
    (hd : towerContext T ⊢[PRAAx] le one d)
    (hj : towerContext T ⊢[PRAAx] le j (circleCutoff p l d Tq))
    (large : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (right :
      let Hd := headTable qh lh jm dh (centeredVertex J one zero one zero) mh
      let K := modelCap (var 1) (var 3) J N p l d
      let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let Q := kernelTable p l d (circleCutoff p l d Tq)
      let P := productTable G dg J X Q (circleCutoff p l d Tq*two)
      let S := samples P (dg+circleCutoff p l d Tq*two) one
      let m := sampleCount (dg+circleCutoff p l d Tq*two)
      let i := failingIndex P S m (one+A) one
      let w := entry S i
      (positive (qadd w (point w))::lt i m::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate Q w)) A one)
    (left :
      let Hd := headTable qh lh jm dh (centeredVertex J one zero one zero) mh
      let K := modelCap (var 1) (var 3) J N p l d
      let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let Q := kernelTable p l d (circleCutoff p l d Tq)
      let P := productTable G dg J X Q (circleCutoff p l d Tq*two)
      let S := samples P (dg+circleCutoff p l d Tq*two) one
      let m := sampleCount (dg+circleCutoff p l d Tq*two)
      let i := failingIndex P S m (one+A) one
      let w := entry S i
      (positive (qnegative (qadd w (point w)))::lt i m::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate Q w)) A one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  refine tower_supply_of_newman_bound T A₀ J k u N X
    (headTable qh lh jm dh (centeredVertex J one zero one zero) mh) p l d
    (circleCutoff p l d Tq) j A hM h4 he level hN hk hk0 hX hd hj large ?_
  intro K G dg Q P S m i w
  exact .orE (half_circle_cases w) right left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadNewman
