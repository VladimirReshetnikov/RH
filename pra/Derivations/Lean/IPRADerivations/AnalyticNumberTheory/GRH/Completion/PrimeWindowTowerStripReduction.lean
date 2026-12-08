import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerStripBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerWindowReduction

/-!
# The tower statement from inequalities between parameters

In the context `PrimeWindowTowerRefutation.towerContext T` the base is `M = var 1`, the exponent is
`A = var 2`, the level is `e = var 3`, the width is `W = var 4` and the start of the window is
`L = var 0`.

* `shallow_bound`: the bound for the corrected function of Newman's method times the kernel at a
  sample point `w` of the unit circle with `Re w < X/Us`, in an arbitrary extension of the context
  `towerContext T`, from `PrimeWindowTowerStripBound.corrected_shallow`. It contains the two analytic
  hypotheses `left` (`Re w ≤ 0`) and `strip` (`0 ≤ Re w < X/Us`) of
  `PrimeWindowTowerWindowReduction.tower_supply_of_strip_and_left`.
* `tower_supply_of_parameters`: `towerSupply T` from inequalities between the parameters only. No
  analytic hypothesis is left.

The parameter `l` of the kernel is `shiftTop X d c₀ L`. In comparison with
`tower_supply_of_strip_and_left`, the hypothesis `shift` is proved, `Tq ≤ P` is replaced by the
stronger `cutoff (circleRadius p l d) Tq ≤ P`, and the constant `A` has to satisfy
`shallowCap M e J N (W^A) ≤ A` in addition to `1 + tailCap (M^e) Us ≤ A`.

The module does not choose the parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerStripReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (bounded_radius_mono_same unit)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalExponentialTail (cutoff)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded qnegative qsub)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerExponentCut (shiftTop shift_top_le)
open PrimeWindowTowerHeadAgreement (rowError)
open PrimeWindowTowerHeadBound (rowCap)
open PrimeWindowTowerHeadTable (headTable)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerLeftOrder (left_sign)
open PrimeWindowTowerLeftRows (shallow shallow_of_left)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext)
open PrimeWindowTowerScheduleClassSum (beta cutoffX precision principalStage tableStage
  towerThreshold)
open PrimeWindowTowerStripBound (corrected_shallow shallowCap)
open PrimeWindowTowerTailReduction (failingGuard failingPoint failing_point_unit)
open PrimeWindowTowerTransferCircle (headDegree headMesh)
open PrimeWindowTowerTransferRounding (circleDen reNeg rePos)
open PrimeWindowTowerTransferStage (table_stage_clock table_stage_uniform)
open PrimeWindowTowerWindowReduction
open PrimeWindowTowerWindowTail (tailCap)
open QuadraticRightBoxGrid (centeredVertex)

/-- `2 ≤ M`. -/
theorem context_two (T : PTm 2) : towerContext T ⊢[PRAAx] le two (var 1) :=
  le_trans (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two Common.one_le_two))
    (DiophantineNumberTheory.Coprime.dvd_le'
      (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two))
      (context_four T) (Common.pos_of_one_le (context_base T)))

/-- `T ≤ cutoff R T`. -/
theorem accuracy_le_cutoff {n : ℕ} {Γ : List (Fm PTm n)} (R T : PTm n) :
    Γ ⊢[PRAAx] le T (cutoff R T) := by
  unfold cutoff ExponentialTail.Nt
  ipra_le 2*𝔞 R+2*𝔞 R*𝔞 R+4

section Sides

variable (T : PTm 2) (A₀ J H N g ρ R X Us p d Tq c₀ A : PTm 5)

/-- **The bound at a sample point left of the line `Re w = X/Us`.** The list `Δ` is an arbitrary
extension of the context of the sample point. -/
theorem shallow_bound (Δ : List (Fm PTm 5))
    (lift : ∀ φ : Fm PTm 5, (towerContext T ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ))
    (w : PTm 5) (hu : Δ ⊢[PRAAx] PrimeRemainderCauchyScaledCircle.unitCircle w)
    (side : Δ ⊢[PRAAx] shallow X Us w)
    (level : towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw N A₀))
    (large : towerContext T ⊢[PRAAx] le (towerThreshold (var 1) A₀ J) N)
    (hUs : towerContext T ⊢[PRAAx] le one Us)
    (hR : towerContext T ⊢[PRAAx]
      le (scheduledRadius (pw (var 1) (var 3)) N+principalRadius (var 1) J) R)
    (hX : towerContext T ⊢[PRAAx] le (two*R) X)
    (hd : towerContext T ⊢[PRAAx] le one d)
    (curvature : towerContext T ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (radius : towerContext T ⊢[PRAAx]
      le (num 6*(var 4+pw (var 4) (var 2))+num 4) (circleRadius p (shiftTop X d c₀ (var 0)) d))
    (payT : towerContext T ⊢[PRAAx]
      le ((kernelCap p (shiftTop X d c₀ (var 0)) d*kernelCap p (shiftTop X d c₀ (var 0)) d)*
            ((one*num 4+pw (num 3) (circleRadius p (shiftTop X d c₀ (var 0)) d)*num 4)+one)+
            (circleCap p (shiftTop X d c₀ (var 0)) d+one))
        (pw two Tq))
    (degree : towerContext T ⊢[PRAAx]
      le (cutoff (circleRadius p (shiftTop X d c₀ (var 0)) d) Tq)
        (precision (var 1) (var 3) J H N g ρ))
    (width : towerContext T ⊢[PRAAx] le (two*(X*X)+num 4) (var 4))
    (gapUs : towerContext T ⊢[PRAAx] le (var 4+pw (var 4) (var 2)) (two*Us))
    (hA : towerContext T ⊢[PRAAx] le (shallowCap (var 1) (var 3) J N (pw (var 4) (var 2))) A) :
    let P := precision (var 1) (var 3) J H N g ρ
    Δ ⊢[PRAAx]
      bounded
        (qmul
          (qadd
            (newmanFunction (var 1) (var 3) J (tableStage (var 1) (var 3) J N g ρ)
              (reportStage (var 1) J (principalStage (var 1) (var 3) J H N g ρ)) (circlePoint J X w))
            (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
              (evaluate
                (headTable (pw (var 1) (var 3)) P (headMesh P (pw (var 4) (var 2)))
                  (headDegree P (pw (var 4) (var 2))) (centeredVertex J one zero one zero) (var 0))
                (circlePoint J X w))))
          (evaluate (kernelTable p (shiftTop X d c₀ (var 0)) d
            (circleCutoff p (shiftTop X d c₀ (var 0)) d Tq)) w)) A one := by
  intro P
  let B : PTm 5 := pw (var 4) (var 2)
  have hRX : towerContext T ⊢[PRAAx] le R X :=
    le_trans (le_congr (one_mul R) (.eqRefl _) (mul_le_mul_right R Common.one_le_two)) hX
  have hN : towerContext T ⊢[PRAAx] le (PrimeWindowTowerGuard.guardThreshold (var 1) A₀) N :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large
  have wide : towerContext T ⊢[PRAAx] le (B+X*X) (two*Us) := by
    have gapUs' : towerContext T ⊢[PRAAx] le (var 4+B) (two*Us) := gapUs
    ipra_le sl gapUs'+sl width+𝔞 (X*X)+4
  have radius' : towerContext T ⊢[PRAAx]
      le (two*B+num 4) (circleRadius p (shiftTop X d c₀ (var 0)) d) := by
    have r : towerContext T ⊢[PRAAx]
      le (num 6*(var 4+B)+num 4) (circleRadius p (shiftTop X d c₀ (var 0)) d) := radius
    ipra_le sl r+6*𝔞 (var 4)+4*𝔞 B
  exact bounded_radius_mono_same (le_refl one) (lift _ hA)
    (corrected_shallow (var 1) A₀ (var 3) J (tableStage (var 1) (var 3) J N g ρ)
      (principalStage (var 1) (var 3) J H N g ρ) N X w Us p d c₀ Tq (var 0) B P
      (headMesh P B) P
      (lift _ (context_two T)) (lift _ (context_four T)) (lift _ (context_level T)) (lift _ level)
      (lift _ hN) (lift _ (table_stage_uniform (var 1) (var 3) J N g ρ))
      (lift _ (table_stage_clock (var 1) (var 3) J N g ρ)) (lift _ (le_trans hR hRX)) (lift _ hd)
      (lift _ hUs) hu side (lift _ (context_start_upper T)) (lift _ curvature) (lift _ wide)
      (lift _ radius') (lift _ degree) (lift _ payT))

end Sides

/-! ## The reduction -/

/-- **The tower statement from inequalities between parameters.** The free parameters are terms in
the base `M = var 1`, the exponent `A = var 2`, the level `e = var 3`, the width `W = var 4` and the
start `L = var 0`. -/
theorem tower_supply_of_parameters (T : PTm 2)
    (A₀ J H N g ρ R Kt X Us p d Tq c₀ j A : PTm 5)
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
    (radius : towerContext T ⊢[PRAAx]
      le (num 6*(var 4+pw (var 4) (var 2))+num 4) (circleRadius p (shiftTop X d c₀ (var 0)) d))
    (payT : towerContext T ⊢[PRAAx]
      le ((kernelCap p (shiftTop X d c₀ (var 0)) d*kernelCap p (shiftTop X d c₀ (var 0)) d)*
            ((one*num 4+pw (num 3) (circleRadius p (shiftTop X d c₀ (var 0)) d)*num 4)+one)+
            (circleCap p (shiftTop X d c₀ (var 0)) d+one))
        (pw two Tq))
    (degree : towerContext T ⊢[PRAAx]
      le (cutoff (circleRadius p (shiftTop X d c₀ (var 0)) d) Tq)
        (precision (var 1) (var 3) J H N g ρ))
    (hj : towerContext T ⊢[PRAAx] le j (circleCutoff p (shiftTop X d c₀ (var 0)) d Tq))
    (largeK : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (width : towerContext T ⊢[PRAAx] le (two*(X*X)+num 4) (var 4))
    (gapUs : towerContext T ⊢[PRAAx] le (var 4+pw (var 4) (var 2)) (two*Us))
    (hA₁ : towerContext T ⊢[PRAAx] le (one+tailCap (pw (var 1) (var 3)) Us) A)
    (hA₂ : towerContext T ⊢[PRAAx] le (shallowCap (var 1) (var 3) J N (pw (var 4) (var 2))) A)
    (pay₁ : towerContext T ⊢[PRAAx]
      le (diskCap (var 1) (var 3) J N*(num 6*kernelCap p (shiftTop X d c₀ (var 0)) d))
        (unit (succ Kt)))
    (pay₂ : towerContext T ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap (var 1) (var 3) J N+(one+diskCap (var 1) (var 3) J N)))*two)*
          (num 6*kernelCap p (shiftTop X d c₀ (var 0)) d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₃ : towerContext T ⊢[PRAAx]
      le (num 5*(num 6*kernelCap p (shiftTop X d c₀ (var 0)) d)) (unit ρ))
    (pay₄ : towerContext T ⊢[PRAAx]
      le ((two*(var 0*rowCap (pw (var 1) (var 3)) (pw (var 4) (var 2)))+
            one*(num 8*((two*one)*(var 0*rowCap (pw (var 1) (var 3)) (pw (var 4) (var 2))))*two))*
          (num 6*kernelCap p (shiftTop X d c₀ (var 0)) d))
        (unit (beta (var 1) (var 3) J N g ρ)))
    (pay₅ : towerContext T ⊢[PRAAx]
      le ((var 0*rowError (pw (var 1) (var 3)) (pw (var 4) (var 2)))*
          (num 6*kernelCap p (shiftTop X d c₀ (var 0)) d))
        (unit (precision (var 1) (var 3) J H N g ρ))) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  have hX1 : towerContext T ⊢[PRAAx] le one X := by
    have hR2 : towerContext T ⊢[PRAAx] le two R :=
      le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius (var 1) J) _) hR)
    ipra_le 2*sl hR2+sl hX+3
  refine tower_supply_of_strip_and_left T A₀ J H N g ρ R Kt X Us p (shiftTop X d c₀ (var 0)) d Tq c₀ j
    A level large hg hUs hUg hH1 hH hR hX hb meshUs hLX hd curvature (shift_top_le X d c₀ (var 0) hX1)
    radius payT (le_trans (accuracy_le_cutoff _ _) degree) hj largeK width gapUs hA₁ pay₁ pay₂ pay₃
    pay₄ pay₅ ?_ ?_
  · intro P k u Hd w
    exact shallow_bound T A₀ J H N g ρ R X Us p d Tq c₀ A _ (fun φ h => h.wk.wk.wk) w
      (failing_point_unit _ J k u N X Hd p _ d Tq A).wk.wk Prf.hyp0 level large hUs hR hX hd curvature
      radius payT degree width gapUs hA₂
  · intro P k u Hd w
    exact shallow_bound T A₀ J H N g ρ R X Us p d Tq c₀ A _ (fun φ h => h.wk.wk) w
      (failing_point_unit _ J k u N X Hd p _ d Tq A).wk
      (shallow_of_left X Us w hX1.wk.wk (left_sign w Prf.hyp0)) level large hUs hR hX hd curvature
      radius payT degree width gapUs hA₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerStripReduction
