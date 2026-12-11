import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillings
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Row bounds and row order for a bordered source filling

When the restored global row lies above every old row, the old
ordinals are unchanged. The restored ordinal appears only in the
last slot of each column that gains it.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingRowOrder

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Signum (sg_zero)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed_le_one shorter_height_balance)
open TerminalBorderingFillings (borderFilling border_filling_prefix border_filling_last restoreLocal)

open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restore_local_of_lt (A x a : PTm n) (h : Γ ⊢[PRAAx] lt a x) :
    Γ ⊢[PRAAx] restoreLocal A x a ≐ a := by
  dsimp only [restoreLocal]
  have hz : Γ ⊢[PRAAx] monus (succ a) x ≐ zero := h
  ipra_rw [hz, sg_zero, mul_zero, add_zero]

theorem border_filling_prefix_below (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (shorterHeight p w j))
    (restored : Γ ⊢[PRAAx] entry X j ≐ r) (old : Γ ⊢[PRAAx] lt (entry (entry P j) a) r) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) a ≐ entry (entry P j) a :=
  (border_filling_prefix p w X P j a hj ha).eqTrans
    (restore_local_of_lt _ _ _ (lt_congr (.eqRefl _) restored.eqSymm old))

/-- There is at most one live slot outside the shortened prefix. -/
theorem live_slot_after_shorter_eq (p w j a : PTm n)
    (live : Γ ⊢[PRAAx] lt a (heightAt p j)) (after : Γ ⊢[PRAAx] le (shorterHeight p w j) a) :
    Γ ⊢[PRAAx] a ≐ shorterHeight p w j := by
  have h := add_le_add_left (shorterHeight p w j) (removed_le_one (Γ := Γ) p w j)
  exact le_antisymm (by ipra_le! with [live, shorter_height_balance p w j, h]) after

private theorem border_filling_after_shorter (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (heightAt p j))
    (after : Γ ⊢[PRAAx] le (shorterHeight p w j) a) (restored : Γ ⊢[PRAAx] entry X j ≐ r) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) a ≐ r :=
  (entry_congr (.eqRefl _) (live_slot_after_shorter_eq p w j a ha after)).eqTrans
    ((border_filling_last p w X P j hj (lt_of_le_of_lt after ha)).eqTrans restored)

/-- Each live output row is below the successor height of the global alphabet. -/
theorem border_filling_row_bound (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (heightAt p j))
    (restored : Γ ⊢[PRAAx] entry X j ≐ r)
    (old : Γ ⊢[PRAAx] lt a (shorterHeight p w j) ⟶ lt (entry (entry P j) a) r) :
    Γ ⊢[PRAAx] lt (entry (entry (borderFilling p w X P) j) a) (succ r) := by
  ipra_rcases lt_or_le a (shorterHeight p w j) as hlt | hle with [hj, ha, restored, old]
  · have oldBound := Prf.impE old hlt
    ipra_rw [border_filling_prefix_below p w X P j a r hj hlt restored oldBound]
    ipra_le! with [oldBound]
  · ipra_rw [border_filling_after_shorter p w X P j a r hj ha hle restored]
    ipra_le!

/-- The old strict row order persists in the bordered column. -/
theorem border_filling_row_order (p w X P j a b r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ab : Γ ⊢[PRAAx] lt a b)
    (hb : Γ ⊢[PRAAx] lt b (heightAt p j)) (restored : Γ ⊢[PRAAx] entry X j ≐ r)
    (oldA : Γ ⊢[PRAAx] lt a (shorterHeight p w j) ⟶ lt (entry (entry P j) a) r)
    (oldB : Γ ⊢[PRAAx] lt b (shorterHeight p w j) ⟶ lt (entry (entry P j) b) r)
    (oldOrder : Γ ⊢[PRAAx] lt b (shorterHeight p w j) ⟶
      lt (entry (entry P j) a) (entry (entry P j) b)) :
    Γ ⊢[PRAAx] lt (entry (entry (borderFilling p w X P) j) a) (entry (entry (borderFilling p w X P) j) b) := by
  ipra_rcases lt_or_le b (shorterHeight p w j) as hlt | hle with [hj, ab, hb, restored, oldA, oldB, oldOrder]
  · have ha := lt_of_lt_of_le ab (le_of_lt hlt)
    ipra_rw [border_filling_prefix_below p w X P j a r hj ha restored (Prf.impE oldA ha),
      border_filling_prefix_below p w X P j b r hj hlt restored (Prf.impE oldB hlt)]
    exact Prf.impE oldOrder hlt
  · have ha := lt_congr (.eqRefl _) (live_slot_after_shorter_eq p w j b hb hle) ab
    have old := Prf.impE oldA ha
    ipra_rw [border_filling_prefix_below p w X P j a r hj ha restored old,
      border_filling_after_shorter p w X P j b r hj hb hle restored]
    exact old

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingRowOrder
