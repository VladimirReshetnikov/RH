import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchTransform
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInitialCycle

/-! # Sign of the minor that puts back one common row

The upper and lower selections must either both start at one or
both start at zero. In the latter case the lower height must be
positive, so that the upper selector includes row one. Empty upper
slots impose no condition. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianInitialSelectors (initialRows subst_initialRows)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantLaplace (unitSign subst_unitSign sign_bit_even)
open GaussianTailCycle (matrix)
open TerminalFillingMinorAction (minorTable subst_minorTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h H u U m : PTm n}

/-- Heights h,H on the lower and upper targets, u,U on their sources. -/
def commonStep (h H u U : PTm n) :=
  (H ≐ zero) ⋎ (H ≐ succ h ⋏ ((lt H U ⋏ lt h u) ⋎ (le U H ⋏ le u h ⋏ le one h)))

def turns (h H U : PTm n) := below h H (below H U h (pred h)) zero

ipra_subst [commonStep,turns]

private theorem initial_det (pos : Γ ⊢[PRAAx] le one h) (fit : Γ ⊢[PRAAx] le (succ h) m) :
    Γ ⊢[PRAAx] scalarDet (rotatedInitial h m) (succ h) ≐ unitSign (pred h) := by
  have e := Common.pos_of_one_le pos
  have step := le_congr (congrSucc e) (.eqRefl _) fit
  have a := rotated_initial_det step
  ipra_rw [← e] at a using [subst_rotatedInitial,subst_scalarDet]
  exact a

theorem rotation_minor (fit : Γ ⊢[PRAAx] le H m) (st : Γ ⊢[PRAAx] commonStep h H u U) :
    Γ ⊢[PRAAx] scalarDet (minorTable (matrix m) (selected H U)
      (selector (selected h u) h H m) (succ m) H) H ≐ unitSign (turns h H U) := by
  unfold commonStep at st
  ipra_cases st as [empty,full] with [fit]
  · have z : _ ⊢[PRAAx] turns h H U ≐ zero :=
      of_le _ _ (le_congr empty.eqSymm (.eqRefl _) (zero_le h))
    ipra_rw [z,empty] using [subst_unitSign,subst_selected,subst_selector,subst_scalarDet,subst_minorTable]
    exact (GaussianPolynomialDeterminant.empty_evaluation _ _ _).eqTrans (sign_bit_even _ par_zero).eqSymm
  · have eq := full.andE₁
    have size := le_congr eq (.eqRefl _) fit
    have lt := le_congr (.eqRefl _) eq.eqSymm (le_refl (succ h))
    have top : _ ⊢[PRAAx] turns h H U ≐ below H U h (pred h) := of_lt _ _ lt
    ipra_cases full.andE₂ as [moved,kept] with [eq,size,top]
    · unfold selected
      ipra_rw [top,of_lt h (pred h) moved.andE₁,of_lt _ _ moved.andE₁,of_lt _ _ moved.andE₂,eq]
        using [subst_selector,subst_scalarDet,subst_minorTable,subst_unitSign,subst_tailSelectors]
      exact rotated_tail_det size
    · unfold selected
      ipra_rw [top,of_le h (pred h) kept.andE₁,of_le _ _ kept.andE₁,of_le _ _ kept.andE₂.andE₁,eq]
        using [subst_selector,subst_scalarDet,subst_minorTable,subst_unitSign,subst_initialRows]
      exact initial_det kept.andE₂.andE₂ size

#print axioms subst_commonStep
#print axioms subst_turns
#print axioms rotation_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
