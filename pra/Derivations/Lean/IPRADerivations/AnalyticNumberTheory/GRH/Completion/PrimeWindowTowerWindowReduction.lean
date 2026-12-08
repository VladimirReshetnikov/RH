import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerWindowTail

/-!
# The tower statement from bounds on the strip and on the left half circle

In the context `PrimeWindowTowerRefutation.towerContext T` the base is `M = var 1`, the exponent is
`A = var 2`, the level is `e = var 3`, the width is `W = var 4` and the start of the window is
`L = var 0`; the context says that `2^W ≤ L ≤ 2^(W^A)` and that no prime `p ≡ 1 (mod M^e)` lies in
`[L, 2^W·L]`.

`tower_supply_of_strip_and_left`: `towerSupply T` follows from inequalities between parameters and
from two bounds at the sample point `w` of the unit circle,

    `strip`:  `|(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ A'`   if `0 ≤ Re w < X/Us`,
    `left`:   the same bound                                     if `Re w ≤ 0`,

where the head `Hd` is the sum over `t ≤ L`. The bound `tail` of
`PrimeWindowTowerTailReduction.tower_supply_of_tail_bound` (the part `Re w ≥ X/Us` of the circle)
is proved here, by `PrimeWindowTowerWindowTail.displaced_tail_bound`.

The parameters and their inequalities:

* the level and the schedule: `M^e ≤ N^A₀`, `towerThreshold M A₀ J ≤ N`, `1 ≤ Us ≤ g`, `1 ≤ H ≤ 8`,
  `scheduledRadius + principalRadius ≤ R`, `2·R ≤ X`, `8·R ≤ b`, `2·Us ≤ b`, `L ≤ cutoffX`;
* the kernel: `1 ≤ d`, `4·(p + 2·d) ≤ X·d`, `l·X·logBottom c₀ L ≤ d·logTop c₀ L` (that is
  `l/d ≤ log L/X`; the choice `l = PrimeWindowTowerExponentCut.shiftTop X d c₀ L` satisfies it, by
  `shift_top_le`), `6·(W + W^A) + 4 ≤ circleRadius p l d`, the payment at `2^Tq`, `Tq ≤ P`, and the
  size `(A' + 3)·j!·d^j ≤ p^j` of the kernel at the centre;
* the window: `2·X² + 4 ≤ W` and `W + W^A ≤ 2·Us`;
* the constant: `1 + tailCap (M^e) Us ≤ A'`;
* the five payments of the transfer at the accuracy `1/(6·kernelCap p l d)`.

The module proves neither `strip` nor `left`, and it does not choose the parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded qnegative qsub)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyDecision (intervalEmpty)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerExponentReading (logBottom logTop)
open PrimeWindowTowerHeadAgreement (rowError)
open PrimeWindowTowerHeadBound (rowCap)
open PrimeWindowTowerHeadTable (headTable)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext towerGuards)
open PrimeWindowTowerScheduleClassSum (beta cutoffX precision principalStage tableStage
  towerThreshold)
open PrimeWindowTowerTailReduction (failingGuard failingPoint failing_point_unit
  tower_supply_of_tail_bound)
open PrimeWindowTowerTransferCircle (headDegree headMesh)
open PrimeWindowTowerTransferRounding (circleDen reNeg rePos)
open PrimeWindowTowerWindowTail (displaced_tail_bound tailCap)
open QuadraticRightBoxGrid (centeredVertex)

/-! ## The facts of the context -/

section Context

variable (T : PTm 2)

/-- No prime of the class lies in the window. -/
theorem context_empty :
    towerContext T ⊢[PRAAx] intervalEmpty (pw (var 1) (var 3)) (var 0) (pw two (var 4)*var 0) :=
  Prf.hyp (by simp [towerContext, Syn.shift, pw])

/-- `L ≤ 2^(W^A)`. -/
theorem context_start_upper :
    towerContext T ⊢[PRAAx] le (var 0) (pw two (pw (var 4) (var 2))) :=
  Prf.hyp (by simp [towerContext, Syn.shift, pw])

/-- `2^W ≤ L`. -/
theorem context_start_lower : towerContext T ⊢[PRAAx] le (pw two (var 4)) (var 0) :=
  Prf.hyp (by simp [towerContext, Syn.shift, pw])

/-- `2 ≤ e`. -/
theorem context_level : towerContext T ⊢[PRAAx] le two (var 3) :=
  Prf.hyp (by simp [towerContext, towerGuards, Fm.shift, two, one])

/-- `4 ∣ M`. -/
theorem context_four : towerContext T ⊢[PRAAx] dvd (two*two) (var 1) :=
  Prf.hyp (by simp [towerContext, towerGuards, Fm.shift, dvd, rem, two, one])

/-- `1 ≤ M`. -/
theorem context_base : towerContext T ⊢[PRAAx] le one (var 1) :=
  Prf.hyp (by simp [towerContext, towerGuards, Fm.shift, one])

end Context

/-! ## The reduction -/

/-- **The tower statement from bounds on the strip and on the left half circle.** The free
parameters are terms in the base `M = var 1`, the exponent `A = var 2`, the level `e = var 3`, the
width `W = var 4` and the start `L = var 0`. -/
theorem tower_supply_of_strip_and_left (T : PTm 2)
    (A₀ J H N g ρ R Kt X Us p l d Tq c₀ j A : PTm 5)
    (level : towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw N A₀))
    (large : towerContext T ⊢[PRAAx] le (towerThreshold (var 1) A₀ J) N)
    (hg : towerContext T ⊢[PRAAx] le one g)
    (hUs : towerContext T ⊢[PRAAx] le one Us) (hUg : towerContext T ⊢[PRAAx] le Us g)
    (hH1 : towerContext T ⊢[PRAAx] le one H) (hH : towerContext T ⊢[PRAAx] le H (num 8))
    (hR : towerContext T ⊢[PRAAx]
      le (scheduledRadius (pw (var 1) (var 3)) N+principalRadius (var 1) J) R)
    (hX : towerContext T ⊢[PRAAx] le (two*R) X)
    (hb : towerContext T ⊢[PRAAx] le (num 8*R) (unit (beta (var 1) (var 3) J N g ρ)))
    (meshUs : towerContext T ⊢[PRAAx] le (two*Us) (unit (beta (var 1) (var 3) J N g ρ)))
    (hLX : towerContext T ⊢[PRAAx] le (var 0) (cutoffX (var 1) (var 3) J N g ρ))
    (hd : towerContext T ⊢[PRAAx] le one d)
    (curvature : towerContext T ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (shift : towerContext T ⊢[PRAAx] le (l*(X*logBottom c₀ (var 0))) (d*logTop c₀ (var 0)))
    (radius : towerContext T ⊢[PRAAx]
      le (num 6*(var 4+pw (var 4) (var 2))+num 4) (circleRadius p l d))
    (payT : towerContext T ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two Tq))
    (hTP : towerContext T ⊢[PRAAx] le Tq (precision (var 1) (var 3) J H N g ρ))
    (hj : towerContext T ⊢[PRAAx] le j (circleCutoff p l d Tq))
    (largeK : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (width : towerContext T ⊢[PRAAx] le (two*(X*X)+num 4) (var 4))
    (gapUs : towerContext T ⊢[PRAAx] le (var 4+pw (var 4) (var 2)) (two*Us))
    (hA : towerContext T ⊢[PRAAx] le (one+tailCap (pw (var 1) (var 3)) Us) A)
    (pay₁ : towerContext T ⊢[PRAAx]
      le (diskCap (var 1) (var 3) J N*(num 6*kernelCap p l d)) (unit (succ Kt)))
    (pay₂ : towerContext T ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap (var 1) (var 3) J N+(one+diskCap (var 1) (var 3) J N)))*two)*
          (num 6*kernelCap p l d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₃ : towerContext T ⊢[PRAAx] le (num 5*(num 6*kernelCap p l d)) (unit ρ))
    (pay₄ : towerContext T ⊢[PRAAx]
      le ((two*(var 0*rowCap (pw (var 1) (var 3)) (pw (var 4) (var 2)))+
            one*(num 8*((two*one)*(var 0*rowCap (pw (var 1) (var 3)) (pw (var 4) (var 2))))*two))*
          (num 6*kernelCap p l d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₅ : towerContext T ⊢[PRAAx]
      le ((var 0*rowError (pw (var 1) (var 3)) (pw (var 4) (var 2)))*(num 6*kernelCap p l d))
        (unit (precision (var 1) (var 3) J H N g ρ)))
    (strip :
      let P := precision (var 1) (var 3) J H N g ρ
      let k := tableStage (var 1) (var 3) J N g ρ
      let u := principalStage (var 1) (var 3) J H N g ρ
      let Hd := headTable (pw (var 1) (var 3)) P (headMesh P (pw (var 4) (var 2))) (headDegree P (pw (var 4) (var 2)))
        (centeredVertex J one zero one zero) (var 0)
      let w := failingPoint J k u N X Hd p l d Tq A
      (lt (Us*rePos w) (circleDen X w+Us*reNeg w)::positive (qadd w (point w))::
          failingGuard J k u N X Hd p l d Tq A::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate (kernelTable p l d (circleCutoff p l d Tq)) w)) A one)
    (left :
      let P := precision (var 1) (var 3) J H N g ρ
      let k := tableStage (var 1) (var 3) J N g ρ
      let u := principalStage (var 1) (var 3) J H N g ρ
      let Hd := headTable (pw (var 1) (var 3)) P (headMesh P (pw (var 4) (var 2))) (headDegree P (pw (var 4) (var 2)))
        (centeredVertex J one zero one zero) (var 0)
      let w := failingPoint J k u N X Hd p l d Tq A
      (positive (qnegative (qadd w (point w)))::
          failingGuard J k u N X Hd p l d Tq A::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate (kernelTable p l d (circleCutoff p l d Tq)) w)) A one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  have h4 := context_four T
  have he := context_level T
  have hM : towerContext T ⊢[PRAAx] le two (var 1) :=
    le_trans (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two Common.one_le_two))
      (DiophantineNumberTheory.Coprime.dvd_le'
        (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)) h4
        (Common.pos_of_one_le (context_base T)))
  have hq : towerContext T ⊢[PRAAx] le two (pw (var 1) (var 3)) :=
    le_trans hM (le_congr (pw_one _) (.eqRefl _)
      (pw_le_pw_exp (context_base T) (le_trans Common.one_le_two he)))
  have hR2 : towerContext T ⊢[PRAAx] le two R :=
    le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius (var 1) J) _) hR)
  have hX4 : towerContext T ⊢[PRAAx] le (num 4) X := by ipra_le 2*sl hR2+sl hX
  have mesh : towerContext T ⊢[PRAAx] le (num 4) (unit (beta (var 1) (var 3) J N g ρ)) := by
    ipra_le 8*sl hR2+12+sl hb
  have hLB : towerContext T ⊢[PRAAx]
      le (pw two (var 4)*var 0) (pw two (var 4+pw (var 4) (var 2))) :=
    le_congr (.eqRefl _) (pw_add _ _ _).eqSymm (mul_le_mul_left _ (context_start_upper T))
  refine tower_supply_of_tail_bound T A₀ J H N g ρ R Kt X (pw (var 4) (var 2)) (var 0) Us p l d Tq j
    A (tailCap (pw (var 1) (var 3)) Us) hM h4 he level large hg hUs hUg hH1 hH hR hX hb hd hj largeK
    (context_start_upper T) hLX pay₁ pay₂ pay₃ pay₄ pay₅ hA ?_ strip left
  intro P b k u Hd w
  let Δ := PrimeWindowTowerTransferVertex.deepRight X Us w::positive (qadd w (point w))::
    failingGuard J k u N X Hd p l d Tq A::towerContext T
  have up {φ : Fm PTm 5} (h : towerContext T ⊢[PRAAx] φ) : Δ ⊢[PRAAx] φ := h.wk.wk.wk
  exact displaced_tail_bound (var 1) (var 3) J H N g ρ
    (PrimeWindowTowerTransferRounding.imagIndex X b H w) X w Us (var 4) (var 0)
    (var 4+pw (var 4) (var 2)) p l d Tq c₀ (up hH1) (up hq) (up hd) (up hX4) (up hUs)
    (failing_point_unit _ J k u N X Hd p l d Tq A).wk.wk Prf.hyp0 (up mesh) (up meshUs)
    (up (context_empty T)) (up (context_start_lower T)) (up hLB) (up hLX) (up curvature) (up shift)
    (up width) (up gapUs) (up radius) (up payT) (up hTP)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowReduction
