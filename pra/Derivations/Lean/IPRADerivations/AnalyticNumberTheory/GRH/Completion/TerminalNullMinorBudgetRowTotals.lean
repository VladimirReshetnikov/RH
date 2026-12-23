import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPackedTotal
import IPRADerivations.Foundations.SequenceComposition

/-! # Row counts and residual costs across the whole filling

The two orientations use the same packed columns and selected indices.
Only the mark table changes in the two diagonal terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalNullChoice (marked subst_marked singletons subst_singletons lowColumns subst_lowColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowPart (m V J k : PTm n) := marked m * packedRows V J k (length V)
def tailPart (m K r N : PTm n) := marked m * (singletons zero K N + r * lowColumns K N)
ipra_subst rowPart
ipra_subst tailPart

def rowBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  rowPart (entry (fstT a) (var 0)) (entry (sndT a) (var 0))
    (entry (fstT b) (var 0)) (entry (sndT b) (var 0))

def tailBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  tailPart (entry (fstT a) (var 0)) (entry (sndT a) (var 0)) (fstT b) (sndT b)

def rowTotal (M V J k Q : PTm n) :=
  ap2 (sumF rowBody) Q (pairT (pairT M V) (pairT J k))
def tailTotal (M K r N Q : PTm n) :=
  ap2 (sumF tailBody) Q (pairT (pairT M K) (pairT r N))
ipra_subst rowTotal
ipra_subst tailTotal

theorem row_part_at (M V J k s : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody s (pairT (pairT M V) (pairT J k)) ≐
      rowPart (entry M s) (entry V s) (entry J s) (entry k s) := by
  ipra_eval [rowBody,subst_rowPart,subst_entry]

theorem tail_part_at (M K r N s : PTm n) :
    Γ ⊢[PRAAx] inst2 tailBody s (pairT (pairT M K) (pairT r N)) ≐
      tailPart (entry M s) (entry K s) r N := by
  ipra_eval [tailBody,subst_tailPart,subst_entry]

theorem row_budget {W M H J k r N V K : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J k N)
    (ok : Γ ⊢[PRAAx] usableColumns M N V (length V))
    (hist : Γ ⊢[PRAAx] coversHeights V (length V) K N)
    (cap : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] le (rowPart M V J k + localSum chargeBody W V (length V))
      (rowPart H V J k + tailPart M K r N) :=
  le_trans (packed_total_le prices ok hist) (add_le_add_left _
    (mul_le_mul_left _ (add_le_add_left _ (mul_le_mul_right _ cap))))

#print axioms row_part_at
#print axioms tail_part_at
#print axioms row_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
