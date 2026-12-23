import IPRADerivations.Analysis.LinearAlgebra.Fillings.ColumnCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceChargeColumn
import IPRADerivations.Core.CertificateTactics

/-! Charge a packed column directly. Distinctness is needed only to
bound the residual fee. Duplicate indices in J are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Pigeonhole (cnt noRep)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalFillingKronecker (labelRange)
open TerminalNullChoice (neighborCharge subst_neighborCharge chargeColumn charge_column_at
  charge_column net_column_le marked markedRows low)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pricesAtHeight (W M H J r b h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶
    cell (Syn.shift W) (Syn.shift h) (var 0) ≐
      neighborCharge (Syn.shift M) (Syn.shift H)
        (cnt weightBody (Syn.shift r) (var 0) (Syn.shift J)) (Syn.shift h))
ipra_subst pricesAtHeight [cnt,subst_ap3,Syn.subst_shift,Syn.shift_subst]

def columnPrices (W M H J r b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶
    pricesAtHeight (Syn.shift W) (Syn.shift M) (Syn.shift H) (Syn.shift J)
      (Syn.shift r) (Syn.shift b) (var 0))
ipra_subst columnPrices [Syn.subst_shift,Syn.shift_subst]

theorem column_price_at {W M H J r b h i : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] cell W h i ≐ neighborCharge M H (cnt weightBody r i J) h := by
  ipra_elim prices at h with [hh] using [columnPrices,subst_pricesAtHeight]
    at i with [hi] using [pricesAtHeight,subst_cell,subst_neighborCharge,cnt,subst_ap3]

theorem box_charge_column {W M H J r b V : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (height : Γ ⊢[PRAAx] lt (sndT V) b)
    (labels : Γ ⊢[PRAAx] labelRange (fstT V) (sndT V) b) :
    Γ ⊢[PRAAx] boxCharge W V ≐ chargeColumn M H (fstT V) J r (sndT V) := by
  unfold chargeColumn
  refine box_charge_as_sum _ _ _ _ _ labels ?_
  ipra_enter [hi] with [prices,height] using [subst_entry,subst_columnPrices]
  ipra_rw [charge_column_at]
  exact column_price_at prices height hi

/-- Keep both diagonal contributions in the inequality so that it
can also be summed over packed columns using natural arithmetic. -/
theorem box_charge_column_le {W M H J r b V : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (height : Γ ⊢[PRAAx] lt (sndT V) b)
    (labels : Γ ⊢[PRAAx] labelRange (fstT V) (sndT V) b)
    (distinct : Γ ⊢[PRAAx] noRep weightBody (sndT V) (fstT V)) :
    Γ ⊢[PRAAx] le (marked M * markedRows (fstT V) J r (sndT V) + boxCharge W V)
      (marked H * markedRows (fstT V) J r (sndT V) +
        marked M * (eqb (sndT V) one + low (sndT V) * r)) := by
  have read := box_charge_column prices height labels
  have eq := (congrAdd (.eqRefl _) read).eqTrans (charge_column M H (fstT V) J r (sndT V))
  exact le_congr eq.eqSymm (.eqRefl _) (add_le_add_left _ (net_column_le M _ J r _ distinct))

theorem box_charge_signed {W M H J r b V : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (height : Γ ⊢[PRAAx] lt (sndT V) b)
    (labels : Γ ⊢[PRAAx] labelRange (fstT V) (sndT V) b)
    (distinct : Γ ⊢[PRAAx] noRep weightBody (sndT V) (fstT V)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (boxCharge W V))
      (ZT.ofNat (marked H * markedRows (fstT V) J r (sndT V)) -
       ZT.ofNat (marked M * markedRows (fstT V) J r (sndT V)) +
       ZT.ofNat (marked M * (eqb (sndT V) one + low (sndT V) * r))) := by
  ipra_zle sl (box_charge_column_le prices height labels distinct)

#print axioms column_price_at
#print axioms box_charge_column
#print axioms box_charge_column_le
#print axioms box_charge_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
