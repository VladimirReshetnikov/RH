import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourFunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleTerms

/-!
# The tower statement from one bound for the function of Newman's method times the kernel

`tower_supply_of_newman_bound` is
`PrimeWindowTowerContourFunction.tower_supply_of_function_bound` with the two auxiliary
hypotheses on the kernel discharged:

* the kernel `kernelTable p l d Kq` is at most `kernelCap p l d = 3^(4·p + 6·d + l)` in absolute
  value on the closed unit disk (`PrimeWindowTowerKernelSquare.kernel_bounded`);
* the cap of the polynomial model is `modelCap M e J N p l d = kernelCap p l d·diskCap M e J N`,
  so that the error of the model times the kernel is at most `1`.

The remaining hypotheses, all derivations in the context `towerContext T` (base `M = var 1`, level
exponent `e = var 3`), are

    the guards        2 ≤ M,  4 ∣ M,  2 ≤ e,  M^e ≤ N^A₀,  guardThreshold M A₀ ≤ N,
    the stage floors  uniformStage M e J 1 ≤ k,  clock 0 ≤ k,
    the radius        scheduledRadius (M^e) N + principalRadius M J ≤ X,
    the floor         1 ≤ d,  j ≤ Kq,  (A + 3)·j!·d^j ≤ p^j,

and the bound `bound`: at the computed sample point `w` of the unit circle, with `z = c + w/X`,

    |(newmanFunction(z) + (z - c)·Hd(z))·kernelTable(w)| ≤ A,

for an arbitrary coefficient table `Hd`. The module is conditional on `bound`; it does not
construct `Hd` and proves no bound for the function on the circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourNewman

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskDyadicMean (sampleCount sample_row_unit samples)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerAlgebra (unit_bounded)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourCorrected (correctedDegree correctedModel)
open PrimeWindowTowerContourFunction (circlePoint tower_supply_of_function_bound)
open PrimeWindowTowerContourMeanBound (failingIndex)
open PrimeWindowTowerContourTable (productTable)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelSquare (kernelCap kernel_bounded)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext)
open PrimeWindowTowerScheduleTerms (le_unit)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cap of the polynomial model for which its error times the kernel is at most `1`. -/
def modelCap (M e J N p l d : PTm n) : PTm n := kernelCap p l d*diskCap M e J N

/-- **The tower statement from one bound at one computed sample point.** -/
theorem tower_supply_of_newman_bound (T : PTm 2)
    (A₀ J k u N X Hd p l d Kq j A : PTm 5)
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
    (hj : towerContext T ⊢[PRAAx] le j Kq)
    (large : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (bound :
      let K := modelCap (var 1) (var 3) J N p l d
      let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let Q := kernelTable p l d Kq
      let P := productTable G dg J X Q (Kq*two)
      let S := samples P (dg+Kq*two) one
      let m := sampleCount (dg+Kq*two)
      let i := failingIndex P S m (one+A) one
      let w := entry S i
      (lt i m::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate Q w)) A one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  let K := modelCap (var 1) (var 3) J N p l d
  let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let Q := kernelTable p l d Kq
  let P := productTable G dg J X Q (Kq*two)
  let S := samples P (dg+Kq*two) one
  let m := sampleCount (dg+Kq*two)
  let i := failingIndex P S m (one+A) one
  let w := entry S i
  have hi : (lt i m::towerContext T) ⊢[PRAAx] lt i m := Prf.hyp0
  have unitW := (sample_row_unit P (dg+Kq*two) one i hi).andE₂
  have pay : towerContext T ⊢[PRAAx]
      le (kernelCap p l d*diskCap (var 1) (var 3) J N) (unit (succ K)) :=
    le_trans (le_unit _) (unit_monotone (le_succ_self _))
  exact tower_supply_of_function_bound T A₀ J k u K N X Hd p l d Kq j A (kernelCap p l d)
    hM h4 he level hN hk hk0 hX hd hj large pay
    (.andI bound (kernel_bounded p l d Kq w hd.wk (unit_bounded w unitW)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourNewman
