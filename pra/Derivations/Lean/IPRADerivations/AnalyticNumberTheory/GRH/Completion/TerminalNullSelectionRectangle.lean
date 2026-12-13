import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionColumns

/-! Only the live rectangle of directions is inspected by selectors of
bounded height. Agreement on that rectangle gives equality of the
complete selected tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open private tables_eq_of_cells from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionRowEqual (U W m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift U) (Syn.shift i) (var 0) ≐ cell (Syn.shift W) (Syn.shift i) (var 0))
ipra_subst directionRowEqual [Syn.subst_shift,Syn.shift_subst,subst_cell]

def directionRectangle (U W m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ directionRowEqual (Syn.shift U) (Syn.shift W) (Syn.shift m) (var 0))
ipra_subst directionRectangle [Syn.subst_shift,Syn.shift_subst,subst_directionRowEqual]

theorem direction_rectangle_at (U W m N i a : PTm n)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell U i a ≐ cell W i a := by
  have row : Γ ⊢[PRAAx] directionRowEqual U W m i := by
    ipra_elim same at i with [hi] using [directionRectangle,subst_directionRowEqual]
  ipra_elim row at a with [ha] using [directionRowEqual,subst_cell]

theorem selector_range_mono (R h m M : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] selectorRange R h M := by
  unfold selectorRange
  ipra_enter [ha] with [hr,hm] using [subst_selectorRange,subst_entry]
  exact lt_of_lt_of_le (selector_range_at _ _ _ _ hr ha) hm

theorem selected_directions_agree (U W m N R h : PTm n)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] selectedDirections U R h ≐ selectedDirections W R h := by
  apply tables_eq_of_cells
  ipra_enter [ha,hi] with [same,hr,hh] using [subst_directionRectangle,subst_selectorRange,subst_table,subst_cell]
  refine (selected_directions_at _ _ _ _ _ ha hi).eqTrans ?_
  refine .eqTrans ?_ (selected_directions_at _ _ _ _ _ ha hi).eqSymm
  exact direction_rectangle_at _ _ _ _ _ _ same (lt_of_lt_of_le hi hh) (selector_range_at _ _ _ _ hr ha)

#print axioms direction_rectangle_at
#print axioms selector_range_mono
#print axioms selected_directions_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
