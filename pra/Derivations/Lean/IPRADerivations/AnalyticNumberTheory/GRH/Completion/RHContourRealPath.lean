import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily

/-! Start the real continuation at 2 + 1/W and reach (2C+1)/(2E)
exactly. The positive refinement factor D can be chosen after
the required radii of the intermediate disks are known. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPath

open_ipra
open ActualScheduleFamily (stageGrid kernel_numerator_at kernel_denominator_at)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def start (W : PTm n) := two*W+one
def scale (W E D : PTm n) := W*E*D
def steps (W C E D : PTm n) := monus (start W*(two*E)) ((two*C+one)*W)*D

ipra_subst start
ipra_subst scale
ipra_subst steps

theorem scale_positive (W E D : PTm n) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (scale W E D) := by ipra_pos with [hW,hE,hD] using [scale]

theorem split (W C E D : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E) :
    Γ ⊢[PRAAx] start W*(two*scale W E D) ≐ steps W C E D*(one*W)+(two*C+one)*W*W*D := by
  have left : Γ ⊢[PRAAx] le ((two*C+one)*W) (start W*(two*E)) := by
    ipra_le! with [mul_le_mul_right W hE,mul_le_mul_right W hC] using [start]
  refine Prf.eqTrans (show Γ ⊢[PRAAx] start W*(two*scale W E D) ≐ start W*(two*E)*W*D by
    unfold scale
    ipra_ring) ?_
  ipra_rw [eq_add_of_le left]
  unfold steps
  ipra_ring

theorem room (W C E D t : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (ht : Γ ⊢[PRAAx] le t (steps W C E D)) :
    Γ ⊢[PRAAx] le (t*(one*W)) (start W*(two*scale W E D)) :=
  le_trans (mul_le_mul_right _ ht) (le_of_eq_add (split W C E D hE hC))

/-- No rounding of the exponent is required at the final stage. -/
theorem finish (g : Grid) (x W C E D : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (hC : Γ ⊢[PRAAx] le C E)
    (hj : Γ ⊢[PRAAx] scalarAt g.kernelNumerator x ≐ start W)
    (hw : Γ ⊢[PRAAx] scalarAt g.kernelDenominator x ≐ W)
    (hu : Γ ⊢[PRAAx] scalarAt g.shiftNumerator x ≐ one)
    (hv : Γ ⊢[PRAAx] scalarAt g.shiftDenominator x ≐ scale W E D) :
    let y := pairT (steps W C E D) x
    let r := stageGrid g
    Γ ⊢[PRAAx] le one (scalarAt r.kernelDenominator y) ⋏
      ((two*C+one)*scalarAt r.kernelDenominator y ≐ scalarAt r.kernelNumerator y*(two*E)) := by
  dsimp only
  ipra_rw [kernel_numerator_at, kernel_denominator_at, hj, hw, hu, hv,
    Common.monus_of_eq (split W C E D hE hC)]
  exact .andI (by ipra_pos with [hW,scale_positive W E D hW hE hD]) (by unfold scale; ipra_ring)

#print axioms room
#print axioms finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPath
