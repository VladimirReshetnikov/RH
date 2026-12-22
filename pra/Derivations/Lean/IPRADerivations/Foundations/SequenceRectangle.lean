import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.BinderTactics

/-! # Interchanging sums indexed by two coded sequences

The first list supplies the row labels. In each row, evaluate a
term at the entries of the second list with a parameter depending
on that row label. The lists may have repeated entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceRectangle

open_ipra
open MasterCertificate (entry subst_entry)
open SequenceEvaluation (applyEntry apply_entry_at)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def grid (f : PTm 2) : PTm 3 :=
  let S := fstT (var 2)
  let E := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  inst2 (applyEntry f) (var 1) (pairT E (pairT z (entry S (var 0))))

private theorem cell (f : PTm 2) (S E z i j : PTm k) :
    Γ ⊢[PRAAx] inst3 (grid f) i j (pairT S (pairT E z)) ≐
      inst2 (applyEntry f) j (pairT E (pairT z (entry S i))) := by
  ipra_eval! [grid,subst_inst2,subst_entry]
  ipra_rw [snd_pair,snd_pair,fst_pair,apply_entry_at] using [subst_inst2,subst_entry]

theorem column_cell (f : PTm 2) (S E z i j : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (grid f)) i (pairT j (pairT S (pairT E z))) ≐
      inst2 f (entry E j) (pairT z (entry S i)) :=
  (Fubini.col_pt _ _ _ _).eqTrans ((cell f S E z i j).eqTrans (apply_entry_at f E _ j))

theorem row_sum (f : PTm 2) (S E z i r : PTm k) :
    Γ ⊢[PRAAx] inst2 (oB (grid f)) i (pairT r (pairT S (pairT E z))) ≐
      ap2 (sumF (applyEntry f)) r (pairT E (pairT z (entry S i))) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hj] using [subst_entry]
  exact (Fubini.row_pt _ _ _ _).eqTrans (cell f _ _ _ _ _)

theorem sum_by_columns (f g : PTm 2) (S E z x n r : PTm k)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift n) ⟶
      inst2 g (var 0) (Syn.shift x) ≐ ap2 (sumF (applyEntry f)) (Syn.shift r)
        (pairT (Syn.shift E) (pairT (Syn.shift z) (entry (Syn.shift S) (var 0)))))) :
    Γ ⊢[PRAAx] ap2 (sumF g) n x ≐
      ap2 (sumF (pB (grid f))) r (pairT n (pairT S (pairT E z))) := by
  refine Prf.eqTrans ?_ (fubini (grid f) n r _)
  apply sum_congr_bounded
  ipra_enter [hi]
  exact (rows.allOpen.wk.impE hi).eqTrans (row_sum f _ _ _ _ _).eqSymm

#print axioms column_cell
#print axioms row_sum
#print axioms sum_by_columns

end LeanProofs.IPRA.Foundations.SequenceRectangle
