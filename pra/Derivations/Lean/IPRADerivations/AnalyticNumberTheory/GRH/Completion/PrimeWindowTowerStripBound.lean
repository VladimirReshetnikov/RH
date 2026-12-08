import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerLeftHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferCircle

/-!
# The corrected function of Newman's method times the kernel, left of the line `Re w = X/Us`

Let `w` be a point of the unit circle with `Re w < X/Us` (`PrimeWindowTowerLeftRows.shallow X Us w`),
let `z = c + w/X`, let `Hd` be the head table over `t ≤ L ≤ 2^B` and let
`Q = kernelTable p l d (circleCutoff p l d T)` be the kernel.

* `function_shallow`: `|newmanFunction(z)·Q(w)| ≤ 2·(1 + diskCap M e J N)`.
* `corrected_shallow`:

      |(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ shallowCap M e J N B
        = 2·(1 + diskCap M e J N) + headCap (M^e) B.

The region contains the left half circle and the strip `0 ≤ Re w < X/Us`; the two cases are
distinguished only in `PrimeWindowTowerLeftRows`. The parameter `l` is
`PrimeWindowTowerExponentCut.shiftTop X d c₀ L = ⌊d·log L/X⌋`. The other hypotheses are inequalities
between the parameters:

    1 ≤ d,   1 ≤ Us,   scheduledRadius + principalRadius ≤ X,   4·(p + 2·d) ≤ X·d,   B + X² ≤ 2·Us,
    2·B + 4 ≤ circleRadius p l d,   cutoff (circleRadius p l d) T ≤ P,
    kernelCap²·(4 + 4·3^R + 1) + (3^R + 1) + 1 ≤ 2^T,

where `P` is the precision in the degree `headDegree P B` of the head table.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerStripBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalExponentialTail (cutoff lastIndex last_successor)
open GaussianRationalHorner (evaluate qadd qadd_canonical qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowTowerContourFunction (circlePoint circle_point_near)
open PrimeWindowTowerExponentCut (shiftTop shift_top_le shift_top_next)
open PrimeWindowTowerExponentReading (logBottom logTop log_bottom_positive log_top_le)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerHeadTable (headTable)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerLeftHead (displaced_head_shallow headCap)
open PrimeWindowTowerLeftRows (kernel_shallow shallow)
open PrimeWindowTowerModelBound (diskCap newman_function_bounded_disk)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerTransferCircle (headDegree)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound for the corrected function times the kernel left of the line `Re w = X/Us`. -/
def shallowCap (M e J N B : PTm n) : PTm n := (one+diskCap M e J N)*two+headCap (pw M e) B

/-- The degree of the head table is past the tail index of the kernel. -/
theorem head_degree_tail (R T P B : PTm n) (h : Γ ⊢[PRAAx] le (cutoff R T) P) :
    Γ ⊢[PRAAx] le (lastIndex R T) (headDegree P B) := by
  have e := natEq (last_successor (Γ := Γ) R T)
  unfold headDegree
  ipra_le sl h+1+4*𝔞 P+5*𝔞 (B*monus (PrincipalWeightedRowBudget.outer one) one) with e

/-- `λ·X ≤ B` for `λ·X ≤ log L` and `L ≤ 2^B`. -/
theorem shift_le_exponent (X d c₀ L B : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hLB : Γ ⊢[PRAAx] le L (pw two B)) :
    Γ ⊢[PRAAx] le (shiftTop X d c₀ L*X) (d*B) := by
  have shift := shift_top_le X d c₀ L hX
  have top := log_top_le c₀ L B hLB
  apply Common.mul_cancel_le (log_bottom_positive c₀ L)
  ipra_le sl shift+𝔞 d*sl top

section Bound

variable (M A e J k u N X w Us p d c₀ T L B lh jm P : PTm n)

/-- **The function of Newman's method times the kernel.** -/
theorem function_shallow
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k) (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hX : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) X)
    (hd : Γ ⊢[PRAAx] le one d) (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p (shiftTop X d c₀ L) d))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p (shiftTop X d c₀ L) d*kernelCap p (shiftTop X d c₀ L) d)*
            ((one*num 4+pw (num 3) (circleRadius p (shiftTop X d c₀ L) d)*num 4)+one)+
            (circleCap p (shiftTop X d c₀ L) d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul (newmanFunction M e J k (reportStage M J u) (circlePoint J X w))
        (evaluate (kernelTable p (shiftTop X d c₀ L) d (circleCutoff p (shiftTop X d c₀ L) d T)) w))
      ((one+diskCap M e J N)*two) one := by
  have hX2 : Γ ⊢[PRAAx] le two X :=
    le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hX)
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX2
  exact bounded_product_one
    (newman_function_bounded_disk M A e J k u N X (circlePoint J X w) hM h4 he level hN hk hk0
      (qadd_canonical _ _) hX (circle_point_near J X w hX1 hu))
    (kernel_shallow p (shiftTop X d c₀ L) d T X w Us B hd hX2 hUs hu side curvature
      (shift_le_exponent X d c₀ L B hX1 hLB) wide radius pay)

/-- **The corrected function times the kernel.** -/
theorem corrected_shallow
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k) (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hX : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) X)
    (hd : Γ ⊢[PRAAx] le one d) (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p (shiftTop X d c₀ L) d))
    (degree : Γ ⊢[PRAAx] le (cutoff (circleRadius p (shiftTop X d c₀ L) d) T) P)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p (shiftTop X d c₀ L) d*kernelCap p (shiftTop X d c₀ L) d)*
            ((one*num 4+pw (num 3) (circleRadius p (shiftTop X d c₀ L) d)*num 4)+one)+
            (circleCap p (shiftTop X d c₀ L) d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (qadd
          (newmanFunction M e J k (reportStage M J u) (circlePoint J X w))
          (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
            (evaluate
              (headTable (pw M e) lh jm (headDegree P B) (centeredVertex J one zero one zero) L)
              (circlePoint J X w))))
        (evaluate (kernelTable p (shiftTop X d c₀ L) d (circleCutoff p (shiftTop X d c₀ L) d T)) w))
      (shallowCap M e J N B) one := by
  have hX2 : Γ ⊢[PRAAx] le two X :=
    le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hX)
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX2
  exact bound_congr (distribute_right _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_one
      (function_shallow M A e J k u N X w Us p d c₀ T L B hM h4 he level hN hk hk0 hX hd hUs hu side
        hLB curvature wide radius pay)
      (displaced_head_shallow p (shiftTop X d c₀ L) d T X w Us B (pw M e) lh J jm c₀ L
        (headDegree P B) hd hX2 hUs hu side hLB (shift_top_next X d c₀ L hX1) curvature
        (shift_le_exponent X d c₀ L B hX1 hLB) wide radius (head_degree_tail _ _ P B degree) pay))

end Bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerStripBound
