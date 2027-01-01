import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDroppedMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingKeptMinor

/-! # The two cases of the branching minor identity

Select the first columns if the height is unchanged and skip the
first column if the last row was appended. Both cases use the same
eliminated matrix and the same power of the pivot, computed from
the upper height. No division is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction
  (minorTable subst_minorTable selectionIn subst_selectionIn)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianColumnElimination (eliminate subst_eliminate)
open GaussianInitialSelectors (initialRows subst_initialRows initial_in)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_canonical)
open GaussianScalarDeterminantLaplace (unitSign subst_unitSign)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h H m P : PTm n}

def selected (h H : PTm n) := below h H (tailSelectors h) (initialRows h)

def transform (F m : PTm n) := eliminate F (entry F m) m

def clearing (F m H : PTm n) := power (cell F m zero) (pred H)

def multiplier (F m h H : PTm n) :=
  below h H (qmul (unitSign h) (cell F m zero)) qone

ipra_subst [selected,transform,clearing,multiplier]

theorem selected_in (lo : Γ ⊢[PRAAx] le h H) (fit : Γ ⊢[PRAAx] le H m) :
    Γ ⊢[PRAAx] selectionIn (selected h H) h m := by
  unfold selected
  ipra_cases lt_or_le h H as [drop,keep] with [lo,fit]
  · ipra_rw [of_lt _ _ drop] using [subst_selectionIn]
    exact tail_in (lt_of_lt_of_le drop fit)
  · ipra_rw [of_le _ _ keep] using [subst_selectionIn]
    exact initial_in _ _ (le_trans lo fit)

theorem selected_minor (F : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (lo : Γ ⊢[PRAAx] le h H) (hi : Γ ⊢[PRAAx] le H (succ h)) (fit : Γ ⊢[PRAAx] le H m) :
    Γ ⊢[PRAAx] qmul (clearing F m H)
        (scalarDet (minorTable F (selector P h H m) (initialRows H) (succ m) H) H) ≐
      qmul (multiplier F m h H)
        (scalarDet (minorTable (transform F m) P (selected h H) m h) h) := by
  unfold multiplier selected clearing
  ipra_cases lt_or_le h H as [drop,keep] with [p,lo,hi,fit]
  · ipra_rw [of_lt (qmul (unitSign h) (cell F m zero)) qone drop,
      of_lt (tailSelectors h) (initialRows h) drop,le_antisymm hi drop,pred_succ] using
      [subst_qmul,subst_power,subst_scalarDet,subst_minorTable,subst_selector,subst_initialRows]
    exact dropped_minor F p (lt_of_lt_of_le drop fit)
  · ipra_rw [of_le (qmul (unitSign h) (cell F m zero)) qone keep,
      of_le (tailSelectors h) (initialRows h) keep,le_antisymm keep lo] using
      [subst_qmul,subst_power,subst_scalarDet,subst_minorTable,subst_selector,subst_initialRows]
    exact (kept_minor F p (le_trans lo fit)).eqTrans
      (one_mul_canonical _ (scalar_det_canonical _ _)).eqSymm

#print axioms selected_in
#print axioms selected_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
