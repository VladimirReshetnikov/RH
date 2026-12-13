import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetJoin

/-! Collect ordinal prices at each height and separate the label
charges on the selector list belonging to one site. -/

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
open MinorBudget (orderFees detBody chargeBody boxCharge localSum)
open MinorSource (repeatSite subst_repeatSite)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sums (R Q N : PTm n) := table orderFees Q N R
ipra_subst sums

theorem sums_at (R Q N s h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (sums R Q N) s h ≐ weight (cell R s h) h := by
  refine (table_lookup orderFees _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [orderFees,subst_weight,subst_cell]

theorem local_price_at (R W I L Q N s V r j : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hj : Γ ⊢[PRAAx] lt j r) (hh : Γ ⊢[PRAAx] lt (sndT (entry V j)) N) :
    Γ ⊢[PRAAx] inst2 columnBody j (columnData R W I L (repeatSite s r) V) ≐
      I * inst2 detBody j (pairT (entry (sums R Q N) s) V) +
      L * inst2 chargeBody j (pairT (entry W s) V) := by
  have e : Γ ⊢[PRAAx] entry (repeatSite s r) j ≐ s := by
    refine (sequence_decode (var 1) hj).eqTrans ?_
    ipra_eval []
  refine (column_at _ _ _ _ _ _ _).eqTrans ((column_congr _ _ _ _ e (.eqRefl _)).eqTrans ?_)
  exact congrAdd (congrMul (.eqRefl _)
    ((MinorBudget.determinant_at _ _ _).eqTrans (sums_at R Q N s _ hs hh)).eqSymm)
    (congrMul (.eqRefl _) (MinorBudget.charge_at _ _ _).eqSymm)

theorem site_price (R W I L Q N s V r : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (size : Γ ⊢[PRAAx] MinorBudget.bounded V r N) :
    Γ ⊢[PRAAx] total R W I L (repeatSite s r) V r ≐
      I * localSum detBody (entry (sums R Q N) s) V r +
      L * localSum chargeBody (entry W s) V r := by
  unfold total localSum
  apply sum_prices
  ipra_enter [hj] with [hs] using [subst_sums,subst_repeatSite,subst_columnData,subst_entry]
  exact local_price_at _ _ _ _ _ _ _ _ _ _ hs hj (size.allOpen.wk.impE hj)

#print axioms sums_at
#print axioms local_price_at
#print axioms site_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
