import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadNewman

/-!
# The tower statement from a bound for the tail of the class sum times the kernel

Notation of `PrimeWindowTowerTransferCircle`: the schedule at the base `M`, the level `e`, the
chart `J`, the height `H`, the disk denominator `N`, the gap `g` and the accuracy `ρ` has the mesh
`1/b`, `b = 2^β`, and the precision `P`; `c` is the pole, `z = circlePoint J X w = c + w/X`, and
`z' = roundedVertex J X b H w` is the vertex of the mesh next to `z`, with the indices
`(a, j) = (realIndex X b w, imagIndex X b H w)`. The head table is
`Hd = headTable (M^e) P (headMesh P B) (headDegree P B) c mh` and the kernel is
`Q = kernelTable p l d Kq`.

* `deep_right_mono`: `deepRight X g' w` implies `deepRight X g w` for `1 ≤ g' ≤ g`.
* `deep_right_of_tail`: for `|w| = 1` with `deepRight X Us w` (`Re(z - c) ≥ 1/Us`, `Us ≤ g`), a
  bound

      |(z' - c)·classTail(z')·Q(w)| ≤ A₁

  gives `|(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ 1 + A₁`. The step is
  `PrimeWindowTowerTransferCircle.transfer_on_circle` at the accuracy `1/(6·kernelCap p l d)` and
  the bound `kernelCap p l d` of the kernel on the unit circle.
* `failingPoint`, `failingGuard`: the computed sample point `w` of the unit circle and the
  hypothesis `i < m` on its index, as in
  `PrimeWindowTowerHeadNewman.tower_supply_of_half_circle_bounds`.
* `tower_supply_of_tail_bound`: `towerSupply T` from three bounds at the sample point `w`:

      `tail`:   `|(z' - c)·classTail(z')·Q(w)| ≤ A₁`             if `Re w ≥ 0` and `Re w ≥ X/Us`,
      `strip`:  `|(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ A`   if `Re w ≥ 0` and `Re w < X/Us`,
      `left`:   the same bound                                    if `Re w ≤ 0`,

  where `1 + A₁ ≤ A`. In the first the function of Newman's method no longer occurs: the bounded
  quantity is the displacement of the vertex times the sum of the summands
  `entryWeight … t · progressionValue (M^e) t` of the scheduled class sum at the vertex over
  `mh < t ≤ cutoffX`, times the kernel.

The other hypotheses of `tower_supply_of_tail_bound` are inequalities between the parameters:
the guards of the tower context, `1 ≤ Us ≤ g`, `1 ≤ H ≤ 8`,
`scheduledRadius + principalRadius ≤ R`, `2·R ≤ X`, `8·R ≤ b`, `mh ≤ 2^B`, `mh ≤ cutoffX`, the
conditions on the kernel, and the five payments of `transfer_on_circle` at
`1/Q = 1/(6·kernelCap p l d)`. The module proves none of the three bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskDyadicMean (sampleCount sample_row_unit samples)
open GaussianCoefficientNameBounds (bounded_radius_mono_same unit)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourCorrected (correctedDegree correctedModel)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerContourMeanBound (failingIndex)
open PrimeWindowTowerContourNewman (modelCap)
open PrimeWindowTowerContourTable (productTable)
open PrimeWindowTowerHeadAgreement (rowError)
open PrimeWindowTowerHeadBound (rowCap)
open PrimeWindowTowerHeadNewman (tower_supply_of_half_circle_bounds)
open PrimeWindowTowerHeadTable (headTable)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCutoff)
open PrimeWindowTowerKernelSquare (kernelCap kernel_bounded)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext)
open PrimeWindowTowerScheduleClassSum (beta cutoffX precision principalStage tableStage
  towerThreshold)
open PrimeWindowTowerTransferCircle (headDegree headMesh transfer_on_circle)
open PrimeWindowTowerTransferRounding (circleDen imagIndex realIndex reNeg rePos roundedVertex)
open PrimeWindowTowerTransferSplit (classTail)
open PrimeWindowTowerTransferStage (table_stage_clock table_stage_uniform)
open PrimeWindowTowerTransferVertex (deepRight deep_sign)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **`deepRight` is monotone in the gap.** -/
theorem deep_right_mono (X g g' w : PTm n) (hg' : Γ ⊢[PRAAx] le one g')
    (h : Γ ⊢[PRAAx] le g' g) (deep : Γ ⊢[PRAAx] deepRight X g' w) :
    Γ ⊢[PRAAx] deepRight X g w := by
  have sign := deep_sign X g' w hg' deep
  unfold deepRight at deep ⊢
  ipra_le sl deep + sl h * sl sign

/-- The kernel cap is positive. -/
theorem kernel_cap_positive (p l d : PTm n) : Γ ⊢[PRAAx] le one (kernelCap p l d) :=
  pw_one_le (Common.one_le_succ (num 2)) _

/-- **From the tail of the class sum to the function of Newman's method, deep in the right half
plane.** -/
theorem deep_right_of_tail (M A e J H N g ρ R K X w B m Us p l d Kq A₁ : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g)
    (hUs : Γ ⊢[PRAAx] le one Us) (hUg : Γ ⊢[PRAAx] le Us g)
    (hH1 : Γ ⊢[PRAAx] le one H) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (hX : Γ ⊢[PRAAx] le (two*R) X)
    (hb : Γ ⊢[PRAAx] le (num 8*R) (unit (beta M e J N g ρ)))
    (hd : Γ ⊢[PRAAx] le one d)
    (hu : Γ ⊢[PRAAx] unitCircle w)
    (deep : Γ ⊢[PRAAx] deepRight X Us w)
    (hmB : Γ ⊢[PRAAx] le m (unit B))
    (hmX : Γ ⊢[PRAAx] le m (cutoffX M e J N g ρ))
    (pay₁ : Γ ⊢[PRAAx] le (diskCap M e J N*(num 6*kernelCap p l d)) (unit (succ K)))
    (pay₂ : Γ ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap M e J N+(one+diskCap M e J N)))*two)*(num 6*kernelCap p l d))
        (unit (beta M e J N g ρ)))
    (pay₃ : Γ ⊢[PRAAx] le (num 5*(num 6*kernelCap p l d)) (unit ρ))
    (pay₄ : Γ ⊢[PRAAx]
      le ((two*(m*rowCap (pw M e) B)+one*(num 8*((two*one)*(m*rowCap (pw M e) B))*two))*
          (num 6*kernelCap p l d))
        (unit (beta M e J N g ρ)))
    (pay₅ : Γ ⊢[PRAAx]
      le ((m*rowError (pw M e) B)*(num 6*kernelCap p l d)) (unit (precision M e J H N g ρ)))
    (tail : Γ ⊢[PRAAx] bounded
      (qmul
        (qmul
          (qsub (roundedVertex J X (unit (beta M e J N g ρ)) H w)
            (centeredVertex J one zero one zero))
          (classTail M e J H N g ρ (realIndex X (unit (beta M e J N g ρ)) w)
            (imagIndex X (unit (beta M e J N g ρ)) H w) m))
        (evaluate (kernelTable p l d Kq) w)) A₁ one) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (qadd
          (newmanFunction M e J (tableStage M e J N g ρ)
            (reportStage M J (principalStage M e J H N g ρ)) (circlePoint J X w))
          (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
            (evaluate
              (headTable (pw M e) (precision M e J H N g ρ)
                (headMesh (precision M e J H N g ρ) B) (headDegree (precision M e J H N g ρ) B)
                (centeredVertex J one zero one zero) m) (circlePoint J X w))))
        (evaluate (kernelTable p l d Kq) w)) (one+A₁) one := by
  let Qw := evaluate (kernelTable p l d Kq) w
  have hCap := kernel_cap_positive (Γ := Γ) p l d
  have hQ : Γ ⊢[PRAAx] le one (num 6*kernelCap p l d) :=
    positive_product _ _ (Common.one_le_succ (num 5)) hCap
  have tr := transfer_on_circle M A e J H N g ρ R K X w B m (num 6*kernelCap p l d) hM h4 he
    level large hg hH1 hH hR hX hb hu (deep_right_mono X g Us w hUs hUg deep) hQ hmB hmX pay₁ pay₂
    pay₃ pay₄ pay₅
  have kb : Γ ⊢[PRAAx] bounded Qw (kernelCap p l d) one :=
    kernel_bounded p l d Kq w hd (unit_bounded w hu)
  have close := distance_radius_mono _ _ _ _ one one hQ (le_refl one)
    (le_of_eq_add (d := zero) (by ipra_ring)) (distance_mul_left_one hQ kb tr)
  have base := bound_congr (qmul_commutative _ Qw) (.eqRefl _) (.eqRefl _) tail
  exact bound_congr (qmul_commutative Qw _) (.eqRefl _) (.eqRefl _)
    (norm_from_distance_same (le_refl one) close base)

/-! ## The sample point of the contour argument -/

/-- The computed sample point of the unit circle at which
`PrimeWindowTowerHeadNewman.tower_supply_of_half_circle_bounds` requires its bounds. -/
def failingPoint (J k u N X Hd p l d Tq A : PTm 5) : PTm 5 :=
  let K := modelCap (var 1) (var 3) J N p l d
  let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let Q := kernelTable p l d (circleCutoff p l d Tq)
  let P := productTable G dg J X Q (circleCutoff p l d Tq*two)
  let S := samples P (dg+circleCutoff p l d Tq*two) one
  let m := sampleCount (dg+circleCutoff p l d Tq*two)
  entry S (failingIndex P S m (one+A) one)

/-- The hypothesis `i < m` on the index of the sample point. -/
def failingGuard (J k u N X Hd p l d Tq A : PTm 5) : Fm PTm 5 :=
  let K := modelCap (var 1) (var 3) J N p l d
  let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let Q := kernelTable p l d (circleCutoff p l d Tq)
  let P := productTable G dg J X Q (circleCutoff p l d Tq*two)
  let S := samples P (dg+circleCutoff p l d Tq*two) one
  let m := sampleCount (dg+circleCutoff p l d Tq*two)
  lt (failingIndex P S m (one+A) one) m

/-- **The sample point lies on the unit circle.** -/
theorem failing_point_unit (Δ : List (Fm PTm 5)) (J k u N X Hd p l d Tq A : PTm 5) :
    (failingGuard J k u N X Hd p l d Tq A::Δ) ⊢[PRAAx]
      unitCircle (failingPoint J k u N X Hd p l d Tq A) :=
  (sample_row_unit _ _ one _ Prf.hyp0).andE₂

/-- **The tower statement from a bound for the tail of the class sum times the kernel, a bound on
the strip and a bound on the left half circle.** In the context `towerContext T` the base is
`M = var 1` and the level is `e = var 3`. -/
theorem tower_supply_of_tail_bound (T : PTm 2)
    (A₀ J H N g ρ R Kt X B mh Us p l d Tq j A A₁ : PTm 5)
    (hM : towerContext T ⊢[PRAAx] le two (var 1))
    (h4 : towerContext T ⊢[PRAAx] dvd (two*two) (var 1))
    (he : towerContext T ⊢[PRAAx] le two (var 3))
    (level : towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw N A₀))
    (large : towerContext T ⊢[PRAAx] le (towerThreshold (var 1) A₀ J) N)
    (hg : towerContext T ⊢[PRAAx] le one g)
    (hUs : towerContext T ⊢[PRAAx] le one Us) (hUg : towerContext T ⊢[PRAAx] le Us g)
    (hH1 : towerContext T ⊢[PRAAx] le one H) (hH : towerContext T ⊢[PRAAx] le H (num 8))
    (hR : towerContext T ⊢[PRAAx]
      le (scheduledRadius (pw (var 1) (var 3)) N+principalRadius (var 1) J) R)
    (hX : towerContext T ⊢[PRAAx] le (two*R) X)
    (hb : towerContext T ⊢[PRAAx] le (num 8*R) (unit (beta (var 1) (var 3) J N g ρ)))
    (hd : towerContext T ⊢[PRAAx] le one d)
    (hj : towerContext T ⊢[PRAAx] le j (circleCutoff p l d Tq))
    (largeK : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (hmB : towerContext T ⊢[PRAAx] le mh (unit B))
    (hmX : towerContext T ⊢[PRAAx] le mh (cutoffX (var 1) (var 3) J N g ρ))
    (pay₁ : towerContext T ⊢[PRAAx]
      le (diskCap (var 1) (var 3) J N*(num 6*kernelCap p l d)) (unit (succ Kt)))
    (pay₂ : towerContext T ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap (var 1) (var 3) J N+(one+diskCap (var 1) (var 3) J N)))*two)*
          (num 6*kernelCap p l d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₃ : towerContext T ⊢[PRAAx] le (num 5*(num 6*kernelCap p l d)) (unit ρ))
    (pay₄ : towerContext T ⊢[PRAAx]
      le ((two*(mh*rowCap (pw (var 1) (var 3)) B)+
            one*(num 8*((two*one)*(mh*rowCap (pw (var 1) (var 3)) B))*two))*
          (num 6*kernelCap p l d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₅ : towerContext T ⊢[PRAAx]
      le ((mh*rowError (pw (var 1) (var 3)) B)*(num 6*kernelCap p l d))
        (unit (precision (var 1) (var 3) J H N g ρ)))
    (hA : towerContext T ⊢[PRAAx] le (one+A₁) A)
    (tail :
      let P := precision (var 1) (var 3) J H N g ρ
      let b := unit (beta (var 1) (var 3) J N g ρ)
      let k := tableStage (var 1) (var 3) J N g ρ
      let u := principalStage (var 1) (var 3) J H N g ρ
      let Hd := headTable (pw (var 1) (var 3)) P (headMesh P B) (headDegree P B)
        (centeredVertex J one zero one zero) mh
      let w := failingPoint J k u N X Hd p l d Tq A
      (deepRight X Us w::positive (qadd w (point w))::
          failingGuard J k u N X Hd p l d Tq A::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qmul (qsub (roundedVertex J X b H w) (centeredVertex J one zero one zero))
              (classTail (var 1) (var 3) J H N g ρ (realIndex X b w) (imagIndex X b H w) mh))
            (evaluate (kernelTable p l d (circleCutoff p l d Tq)) w)) A₁ one)
    (strip :
      let P := precision (var 1) (var 3) J H N g ρ
      let k := tableStage (var 1) (var 3) J N g ρ
      let u := principalStage (var 1) (var 3) J H N g ρ
      let Hd := headTable (pw (var 1) (var 3)) P (headMesh P B) (headDegree P B)
        (centeredVertex J one zero one zero) mh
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
      let Hd := headTable (pw (var 1) (var 3)) P (headMesh P B) (headDegree P B)
        (centeredVertex J one zero one zero) mh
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
  let P := precision (var 1 : PTm 5) (var 3) J H N g ρ
  let b := unit (beta (var 1 : PTm 5) (var 3) J N g ρ)
  let k := tableStage (var 1 : PTm 5) (var 3) J N g ρ
  let u := principalStage (var 1 : PTm 5) (var 3) J H N g ρ
  let Hd := headTable (pw (var 1 : PTm 5) (var 3)) P (headMesh P B) (headDegree P B)
    (centeredVertex J one zero one zero) mh
  let w := failingPoint J k u N X Hd p l d Tq A
  have hR1 : towerContext T ⊢[PRAAx] le one R :=
    le_trans Common.one_le_two
      (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius (var 1) J) _) hR))
  have hRX : towerContext T ⊢[PRAAx] le R X :=
    le_trans (le_congr (one_mul R) (.eqRefl _) (mul_le_mul_right R Common.one_le_two)) hX
  have hN : towerContext T ⊢[PRAAx] le (PrimeWindowTowerGuard.guardThreshold (var 1) A₀) N :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large
  refine tower_supply_of_half_circle_bounds T A₀ J k u N X (pw (var 1) (var 3)) P (headMesh P B)
    (headDegree P B) mh p l d Tq j A hM h4 he level hN
    (table_stage_uniform (var 1) (var 3) J N g ρ) (table_stage_clock (var 1) (var 3) J N g ρ)
    (le_trans hR hRX) hd hj largeK ?_ left
  let Δ := positive (qadd w (point w))::failingGuard J k u N X Hd p l d Tq A::towerContext T
  have unitW : Δ ⊢[PRAAx] unitCircle w := (failing_point_unit _ J k u N X Hd p l d Tq A).wk
  have right : Δ ⊢[PRAAx] bounded
      (qmul
        (qadd
          (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
          (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
            (evaluate Hd (circlePoint J X w))))
        (evaluate (kernelTable p l d (circleCutoff p l d Tq)) w)) A one := by
    refine .orE (lt_or_le (Us*rePos w) (circleDen X w+Us*reNeg w)) strip ?_
    have up {φ : Fm PTm 5} (h : towerContext T ⊢[PRAAx] φ) :
        (le (circleDen X w+Us*reNeg w) (Us*rePos w)::Δ) ⊢[PRAAx] φ := h.wk.wk.wk
    exact bounded_radius_mono_same (le_refl one) (up hA)
      (deep_right_of_tail (var 1) A₀ (var 3) J H N g ρ R Kt X w B mh Us p l d
        (circleCutoff p l d Tq) A₁ (up hM) (up h4) (up he) (up level) (up large) (up hg) (up hUs)
        (up hUg) (up hH1) (up hH) (up hR) (up hX) (up hb) (up hd) unitW.wk Prf.hyp0 (up hmB)
        (up hmX) (up pay₁) (up pay₂) (up pay₃) (up pay₄) (up pay₅) tail)
  exact right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailReduction
