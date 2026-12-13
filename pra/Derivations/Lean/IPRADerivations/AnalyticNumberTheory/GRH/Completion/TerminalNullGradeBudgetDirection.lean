import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetNeighbors

/-! Compare each local series grade to the price of its source slot.
An upper bound on the partner mark suffices for every edge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalNullChoice (neighborCharge subst_neighborCharge neighborTerm marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def tariffs (H b : PTm n) := neighbors a.marks H a.Q b

def direction (D I s t h k i : PTm n) :=
  directionGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts a.forward a.inverse
    a.edges a.r s t h k i D I

def index (b s h k i : PTm n) := columnSlot b s (succ h) k i
ipra_subst index [subst_columnSlot]

def slot (b H D I s h k i : PTm n) :=
  entry (labels a b (tariffs a H b) D I) (index b s h k i)

theorem slot_read (b H D I s h k i : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hh : Γ ⊢[PRAAx] lt (succ h) b) (hk : Γ ⊢[PRAAx] lt k (succ h))
    (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] slot a b H D I s h k i ≐
      I * entry (MinorBudget.feesAt a s (succ h)) k +
      (pw a.p a.J * D) * neighborCharge (entry a.marks s) (entry H s) i (succ h) :=
  (grade_slot a.Q b (MinorBudget.rows a) (tariffs a H b) I (pw a.p a.J * D)
    s (succ h) k i hs hh hk hi).eqTrans (congrAdd
      (congrMul (.eqRefl I) (entry_congr (MinorBudget.rows_at a s (succ h) hs
        (lt_of_lt_of_le hh hb)) (.eqRefl k)))
      (congrMul (.eqRefl _) (neighbor_at a.marks H a.Q b s (succ h) i hs hh hi)))

theorem direction_le (b H D I s t h k i : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hh : Γ ⊢[PRAAx] lt (succ h) b) (hk : Γ ⊢[PRAAx] lt k (succ h))
    (hi : Γ ⊢[PRAAx] lt i b)
    (hm : Γ ⊢[PRAAx] le (marked (entry a.marks t)) (marked (entry H s))) :
    Γ ⊢[PRAAx] le (direction a D I s t h k i) (slot a b H D I s h k i) :=
  le_congr (.eqRefl _) (slot_read a b H D I s h k i hb hs hh hk hi).eqSymm
    (Common.add_le_add (le_refl _) (mul_le_mul_left _ (neighbor_mono _ _ _ _ _ hm)))

#print axioms slot_read
#print axioms direction_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
