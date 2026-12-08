import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalCaps

/-!
# The parameters of the contour argument

All parameters are terms in the base `M`, the exponent `A`, the level `e`, the width `W` and the start
`L` of the window. With `N = scale W` and `V = bulk A W = N^(16·(A + 1))`:

    R = diskRadius = 22·N²,        X = circleX = 2·R + 8,
    d = kernelDen = 4·V,           p = kernelTop = V·2·R,       l = kernelShift = ⌊d·log L/X⌋,

and `Us = g = V`. The chart is `J = 0`, the height is `H = 1`, the stage of the logarithm in `l` is
`c₀ = 0`.

* `kernelClock` (`Tq`): the accuracy of the kernel. It is the sum of the number that has to be at most
  `2^Tq` and of the index `j = centerIndex A`.
* `modelLoad` (`Kt`): the number that has to be at most `2^(Kt + 1)`.
* `load` (`ρ`): the sum of all the numbers that have to be at most `2^ρ`, `2^β`, `P`, `2^P` or the
  cutoff of the class sum, where `β` and `P` are the mesh exponent and the precision of the schedule
  at the accuracy `ρ`. None of these numbers depends on `ρ`.
* `accuracy_le_mesh`, `accuracy_le_precision`, `accuracy_le_cutoff`: `ρ ≤ β`, `ρ ≤ P` and
  `ρ ≤ cutoffX`. Since `x ≤ 2^x`, every summand of `ρ` is below each of the four bounds.
* `curvature_eq`: `4·(p + 2·d) = X·d`.
* `kernel_radius_large`: `6·(W + W^A) + 4 ≤ circleRadius p l d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalParameters

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalExponentialTail (cutoff)
open PrimeWindowTowerExponentCut (shiftTop)
open PrimeWindowTowerFinalScale
open PrimeWindowTowerHeadAgreement (rowError)
open PrimeWindowTowerHeadBound (rowCap)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerScheduleClassSum (beta cutoffX exponent precision precision_mesh sigma tau)
open PrimeWindowTowerScheduleTerms (le_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The terms -/

/-- The radius parameter `R` of the disk. -/
def diskRadius (W : PTm n) : PTm n := num 22*(scale W*scale W)

/-- The inverse radius `X` of the circle. -/
def circleX (W : PTm n) : PTm n := two*diskRadius W+num 8

/-- The denominator `d` of the exponent of the kernel. -/
def kernelDen (A W : PTm n) : PTm n := num 4*bulk A W

/-- The numerator `p` of the exponent of the kernel at the centre. -/
def kernelTop (A W : PTm n) : PTm n := bulk A W*(two*diskRadius W)

/-- The numerator `l` of the linear shift in the exponent of the kernel. -/
def kernelShift (A W L : PTm n) : PTm n := shiftTop (circleX W) (kernelDen A W) zero L

/-- The radius `circleRadius p l d` at the parameters. -/
def kernelRadius (A W L : PTm n) : PTm n :=
  circleRadius (kernelTop A W) (kernelShift A W L) (kernelDen A W)

/-- The bound `kernelCap p l d` at the parameters. -/
def kernelSize (A W L : PTm n) : PTm n :=
  kernelCap (kernelTop A W) (kernelShift A W L) (kernelDen A W)

/-- The number that the accuracy of the kernel has to pay. -/
def kernelLoad (A W L : PTm n) : PTm n :=
  (kernelSize A W L*kernelSize A W L)*((one*num 4+pw (num 3) (kernelRadius A W L)*num 4)+one)+
    (circleCap (kernelTop A W) (kernelShift A W L) (kernelDen A W)+one)

/-- The accuracy `Tq` of the kernel. -/
def kernelClock (A W L : PTm n) : PTm n := kernelLoad A W L+centerIndex A

/-- The number that the cap of the model has to pay. -/
def modelLoad (M A e W L : PTm n) : PTm n := diskCap M e zero (scale W)*(num 6*kernelSize A W L)

/-- The variation of the function over one step of the mesh, times the kernel. -/
def functionLoad (M A e W L : PTm n) : PTm n :=
  (num 8*((two*diskRadius W)*
      (diskCap M e zero (scale W)+(one+diskCap M e zero (scale W))))*two)*(num 6*kernelSize A W L)

/-- The number that pays the error of the class sum. -/
def classLoad (A W L : PTm n) : PTm n := num 5*(num 6*kernelSize A W L)

/-- The variation of the head table over one step of the mesh, times the kernel. -/
def headLoad (M A e W L : PTm n) : PTm n :=
  (two*(L*rowCap (pw M e) (pw W A))+one*(num 8*((two*one)*(L*rowCap (pw M e) (pw W A)))*two))*
    (num 6*kernelSize A W L)

/-- The error of the head table against the sampled weights, times the kernel. -/
def rowLoad (M A e W L : PTm n) : PTm n :=
  (L*rowError (pw M e) (pw W A))*(num 6*kernelSize A W L)

/-- The part of the accuracy that does not contain the kernel. -/
def plainLoad (A W L : PTm n) : PTm n :=
  num 8*diskRadius W+two*bulk A W+L+cutoff (kernelRadius A W L) (kernelClock A W L)

/-- The accuracy `ρ` of the schedule. -/
def load (M A e W L : PTm n) : PTm n :=
  plainLoad A W L+functionLoad M A e W L+classLoad A W L+headLoad M A e W L+rowLoad M A e W L

/-! ## The schedule at the accuracy `ρ` -/

section Schedule

variable (M e J H N g ρ : PTm n)

theorem accuracy_le_mesh : Γ ⊢[PRAAx] le ρ (beta M e J N g ρ) :=
  le_trans (le_add_right ρ _)
    (le_trans (le_add_right (sigma M e J N ρ) _) (le_trans (le_add_left _ _) (le_add_right _ g)))

theorem accuracy_le_precision : Γ ⊢[PRAAx] le ρ (precision M e J H N g ρ) :=
  le_trans (accuracy_le_mesh M e J N g ρ)
    (le_trans (le_add_right _ _) (precision_mesh M e J H N g ρ))

theorem accuracy_le_cutoff (hg : Γ ⊢[PRAAx] le one g) : Γ ⊢[PRAAx] le ρ (cutoffX M e J N g ρ) := by
  let w := PrimeWindowTowerScheduleTerms.payment M J ρ
  let μ := PrimeWindowTowerScheduleClassSum.mu M J
  have first : Γ ⊢[PRAAx] le ρ w := le_add_right _ _
  have second : Γ ⊢[PRAAx] le w (PrimeWindowTowerScheduleTerms.slack g w μ) := by
    unfold PrimeWindowTowerScheduleTerms.slack
    ipra_le 4*𝔞 g+𝔞 w+𝔞 μ+9
  have third : Γ ⊢[PRAAx]
      le (PrimeWindowTowerScheduleTerms.slack g w μ) (tau M e J N g ρ) :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  exact le_trans (le_trans (le_trans first second) third)
    (le_trans (le_unit _)
      (le_trans (le_unit (exponent M e J N g ρ))
        (PrimeWindowTowerScheduleTerms.below_cutoff g _ _ hg (le_refl _))))

/-- A number below the accuracy is below `2^β`. -/
theorem pays_mesh (x : PTm n) (h : Γ ⊢[PRAAx] le x ρ) :
    Γ ⊢[PRAAx] le x (unit (beta M e J N g ρ)) :=
  le_trans (le_trans h (accuracy_le_mesh M e J N g ρ)) (le_unit _)

end Schedule

/-! ## The summands of the accuracy -/

section Load

variable (M A e W L : PTm n)

theorem plain_le : Γ ⊢[PRAAx] le (plainLoad A W L) (load M A e W L) :=
  le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _))
    (le_add_right _ _)

theorem function_le : Γ ⊢[PRAAx] le (functionLoad M A e W L) (load M A e W L) :=
  le_trans (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_right _ _))
    (le_add_right _ _)

theorem class_le : Γ ⊢[PRAAx] le (classLoad A W L) (load M A e W L) :=
  le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_right _ _)

theorem head_le : Γ ⊢[PRAAx] le (headLoad M A e W L) (load M A e W L) :=
  le_trans (le_add_left _ _) (le_add_right _ _)

theorem row_le : Γ ⊢[PRAAx] le (rowLoad M A e W L) (load M A e W L) := le_add_left _ _

theorem radius_load : Γ ⊢[PRAAx] le (num 8*diskRadius W) (load M A e W L) :=
  le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _))
    (plain_le M A e W L)

theorem strip_load : Γ ⊢[PRAAx] le (two*bulk A W) (load M A e W L) :=
  le_trans (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_right _ _))
    (plain_le M A e W L)

theorem start_load : Γ ⊢[PRAAx] le L (load M A e W L) :=
  le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (plain_le M A e W L)

theorem degree_load :
    Γ ⊢[PRAAx] le (cutoff (kernelRadius A W L) (kernelClock A W L)) (load M A e W L) :=
  le_trans (le_add_left _ _) (plain_le M A e W L)

end Load

/-! ## The kernel -/

section Kernel

variable (M A W L : PTm n)

/-- `4·(p + 2·d) = X·d`. -/
theorem curvature_eq :
    Γ ⊢[PRAAx] num 4*(kernelTop A W+two*kernelDen A W) ≐ circleX W*kernelDen A W := by
  unfold kernelTop kernelDen circleX
  ipra_ring

/-- The accuracy of the kernel pays its load. -/
theorem kernel_clock_pays : Γ ⊢[PRAAx] le (kernelLoad A W L) (pw two (kernelClock A W L)) :=
  le_trans (le_add_right _ (centerIndex A)) (le_unit _)

/-- The index `j` is below the cutoff of the kernel. -/
theorem center_index_le :
    Γ ⊢[PRAAx] le (centerIndex A)
      (circleCutoff (kernelTop A W) (kernelShift A W L) (kernelDen A W) (kernelClock A W L)) := by
  let R := circleRadius (kernelTop A W) (kernelShift A W L) (kernelDen A W)
  have first : Γ ⊢[PRAAx] le (centerIndex A) (kernelClock A W L) := le_add_left _ _
  refine le_trans first ?_
  change Γ ⊢[PRAAx] le (kernelClock A W L) (num 16*(R*(R+R)+(R+R)+kernelClock A W L+num 40))
  ipra_le 16*𝔞 (R*(R+R))+32*𝔞 R+15*𝔞 (kernelClock A W L)+640

/-- `6·(W + W^A) + 4 ≤ circleRadius p l d`. -/
theorem kernel_radius_large (large : Γ ⊢[PRAAx] le (threshold M A) W) :
    Γ ⊢[PRAAx] le (num 6*(W+pw W A)+num 4) (kernelRadius A W L) := by
  let V := bulk A W
  let p := kernelTop A W
  let l := kernelShift A W L
  have hV : Γ ⊢[PRAAx] le one V := bulk_positive A W
  have h₁ : Γ ⊢[PRAAx] le W V := width_le M A W large
  have h₂ : Γ ⊢[PRAAx] le (pw W A) V := power_le M A W large
  change Γ ⊢[PRAAx] le (num 6*(W+pw W A)+num 4)
    ((num 4*p+num 6*(num 4*V)+l)+(num 4*p+num 6*(num 4*V)+l))
  ipra_le 6*sl h₁+6*sl h₂+36*sl hV+32+8*𝔞 p+2*𝔞 l

end Kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalParameters
