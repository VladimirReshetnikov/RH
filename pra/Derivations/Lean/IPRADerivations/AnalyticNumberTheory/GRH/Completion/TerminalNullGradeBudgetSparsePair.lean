import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSparseTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPair

/-! # A single table for all directed pairings with selected rows

The grade on an edge uses the union of the two selections. The table
at each end uses all its neighbors, so the same table bounds every
edge. The slot still uses the actual row. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalNullChoice (neighborCharge sparse_dominates sparse_dominates_swap)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : FamilyNetwork n)

def rowTariffs (b : PTm n) := sparseTable a.marks a.forward a.inverse a.Q a.r b

def pairFlag (u w : PTm n) :=
  rowFlag (entry a.marks (dirSite w)) (dirRow w) +
    rowFlag (entry a.marks (partner a u (dirSite w))) (dirRow w)

/-- The row i selects a slot. The flag X is used only by the charge. -/
theorem direction_of_fee (b D I s t h k i X W : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hh : Γ ⊢[PRAAx] lt (succ h) b) (hk : Γ ⊢[PRAAx] lt k (succ h))
    (hi : Γ ⊢[PRAAx] lt i b)
    (cap : Γ ⊢[PRAAx] le (neighborCharge (entry a.marks s) (entry a.marks t) X (succ h))
      (cell (entry W s) (succ h) i)) :
    Γ ⊢[PRAAx] le (direction a D I s t h k X)
      (entry (labels a b W D I) (index b s h k i)) := by
  have read := (grade_slot a.Q b (MinorBudget.rows a) W I (pw a.p a.J * D)
    s (succ h) k i hs hh hk hi).eqTrans (congrAdd
      (congrMul (.eqRefl I) (entry_congr (MinorBudget.rows_at a s (succ h) hs
        (lt_of_lt_of_le hh hb)) (.eqRefl k))) (.eqRefl _))
  exact le_congr (.eqRefl _) read.eqSymm
    (Common.add_le_add (le_refl _) (mul_le_mul_left _ cap))

theorem sparse_item_bound (b D I u w : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (perm : Γ ⊢[PRAAx] a.permutation) (hu : Γ ⊢[PRAAx] lt u a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] fits b w) :
    Γ ⊢[PRAAx] le
      (pairingGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r (dirSite w) u (dirHeight w) (dirIndex w)
        (partnerHeight w) (partnerIndex w) (pairFlag a u w) D I)
      (expense (labels a b (rowTariffs a b) D I) (item a b u w)) := by
  have hs := hw.andE₁
  have ht := both_ends a _ u perm hs hu
  have flags := flag_ends a _ u (dirRow w) perm hs hu
  have hi := fit.andE₂.andE₂
  have left := direction_of_fee a b D I (dirSite w) (partner a u (dirSite w)) _ _ _
    (pairFlag a u w) (rowTariffs a b) hb hs fit.andE₁ hw.andE₂.andE₂.andE₁ hi
    (le_congr (.eqRefl _) (sparse_at _ _ _ _ _ _ _ _ _ hs fit.andE₁ hi).eqSymm
      (sparse_dominates _ _ _ _ _ _ _ ht.andE₂.andE₁ flags.andE₂.andE₁))
  have right := direction_of_fee a b D I (partner a u (dirSite w)) (dirSite w) _ _ _
    (pairFlag a u w) (rowTariffs a b) hb ht.andE₁ fit.andE₂.andE₁ hw.andE₂.andE₂.andE₂.andE₂.andE₁ hi
    (le_congr (.eqRefl _) (sparse_at _ _ _ _ _ _ _ _ _ ht.andE₁ fit.andE₂.andE₁ hi).eqSymm
      (sparse_dominates_swap _ _ _ _ _ _ _ ht.andE₂.andE₂ flags.andE₂.andE₂))
  exact le_congr (.eqRefl _) (expense_atom _ _ _ _).eqSymm
    (Common.add_le_add (mul_le_mul_left _ left) right)

#print axioms direction_of_fee
#print axioms sparse_item_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
