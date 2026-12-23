import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPackedCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRegroup

/-! Price the actual sequence of columns. Only a marked column away
from height one requires a bound on repeated indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalNullChoice (netColumn net net_at net_column_le charge_column marked markedRows
  low subst_low subst_marked subst_markedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem net_unmarked (M F J r h : PTm n) (off : Γ ⊢[PRAAx] M ≐ zero) :
    Γ ⊢[PRAAx] netColumn M F J r h ≐ zero := by
  unfold netColumn
  ipra_sum_zero [_hi] with [off]
  ipra_rw [net_at]
  unfold net marked
  ipra_rw [eqb_of_eq off,monus_self,zero_mul]

private theorem net_singleton (M F J r h : PTm n) (single : Γ ⊢[PRAAx] h ≐ one) :
    Γ ⊢[PRAAx] netColumn M F J r h ≐ marked M * (eqb h one + low h * r) := by
  refine Prf.eqTrans ?_ ((congrMul single (.eqRefl _)).eqTrans (one_mul _))
  unfold netColumn
  ipra_sum_const [_hi] with [single] using [subst_marked,subst_low]
  ipra_rw [net_at]
  unfold net low
  ipra_rw [eqb_of_eq single,monus_self]
  ipra_ring

theorem guarded_net_column (M F J r h : PTm n)
    (distinct : Γ ⊢[PRAAx] neg (M ≐ zero) ⟶ neg (h ≐ one) ⟶ noRep weightBody h F) :
    Γ ⊢[PRAAx] le (netColumn M F J r h) (marked M * (eqb h one + low h * r)) := by
  ipra_rcases eq_or_ne M zero as off | active with [distinct]
  · exact le_congr (net_unmarked M F J r h off).eqSymm (.eqRefl _) (zero_le _)
  ipra_rcases eq_or_ne h one as single | many with [active,distinct]
  · exact le_congr (net_singleton M F J r h single).eqSymm (.eqRefl _) (le_refl _)
  exact net_column_le M F J r h ((distinct.impE active).impE many)

def usableColumn (M b v : PTm n) : Fm PTm n :=
  lt (sndT v) b ⋏ labelRange (fstT v) (sndT v) b ⋏
    (neg (M ≐ zero) ⟶ neg (sndT v ≐ one) ⟶ noRep weightBody (sndT v) (fstT v))
ipra_subst usableColumn

def usableColumns (M b V k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    usableColumn (Syn.shift M) (Syn.shift b) (entry (Syn.shift V) (var 0)))
ipra_subst usableColumns [Syn.subst_shift,Syn.shift_subst]

theorem packed_column_le {W M H J r b v : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (ok : Γ ⊢[PRAAx] usableColumn M b v) :
    Γ ⊢[PRAAx] le (marked M * markedRows (fstT v) J r (sndT v) + boxCharge W v)
      (marked H * markedRows (fstT v) J r (sndT v) +
        marked M * (eqb (sndT v) one + low (sndT v) * r)) := by
  have read := box_charge_column prices ok.andE₁ ok.andE₂.andE₁
  have eq := (congrAdd (.eqRefl _) read).eqTrans (charge_column M H (fstT v) J r (sndT v))
  exact le_congr eq.eqSymm (.eqRefl _)
    (add_le_add_left _ (guarded_net_column M _ J r _ ok.andE₂.andE₂))

def packedRowsBody : PTm 2 :=
  let v := entry (sndT (var 1)) (var 0)
  markedRows (fstT v) (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT v)

def packedRows (V J r k : PTm n) := localSum packedRowsBody (pairT J r) V k
ipra_subst packedRows

theorem packed_rows_at (V J r j : PTm n) :
    Γ ⊢[PRAAx] inst2 packedRowsBody j (pairT (pairT J r) V) ≐
      markedRows (fstT (entry V j)) J r (sndT (entry V j)) := by
  ipra_eval [packedRowsBody,subst_markedRows,subst_entry]

def residualBody : PTm 2 := eqb (var 0) one + low (var 0) * var 1
def residuals (r b : PTm n) := sequence residualBody b r
ipra_subst residuals

theorem residual_at {h b : PTm n} (r : PTm n) (hh : Γ ⊢[PRAAx] lt h b) :
    Γ ⊢[PRAAx] entry (residuals r b) h ≐ eqb h one + low h * r := by
  refine (sequence_decode residualBody hh).eqTrans ?_
  ipra_eval [residualBody,subst_low]

theorem packed_sequence_le {W M H J r b V k : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (ok : Γ ⊢[PRAAx] usableColumns M b V k) :
    Γ ⊢[PRAAx] le (marked M * packedRows V J r k + localSum chargeBody W V k)
      (marked H * packedRows V J r k + marked M * localSum detBody (residuals r b) V k) := by
  unfold packedRows localSum
  ipra_sum_lin on k [hj] with [prices] using [subst_columnPrices,subst_marked,subst_residuals]
  ipra_scope j sh Δ shifting [r]
  have col := ok.allOpen.wk.impE hj
  ipra_rw [packed_rows_at,charge_at,determinant_at,residual_at r' col.andE₁]
  exact packed_column_le prices col

#print axioms guarded_net_column
#print axioms packed_column_le
#print axioms packed_rows_at
#print axioms residual_at
#print axioms packed_sequence_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
