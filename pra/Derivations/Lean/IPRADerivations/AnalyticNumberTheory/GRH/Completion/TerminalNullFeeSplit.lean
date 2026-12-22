import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumnUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceSum
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.DiagonalWeights

/-! # Separate the initial fee on the full gap table

For a fixed source table, a directed column reads only its exponent
and its forward route. The positive columns therefore agree with
those of the unit stride even if the routes fail to be permutations. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps fullGaps positive_gap_at full_gap_at
  subst_positiveGaps subst_fullGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ModularArithmetic (subst_negativePower)
open PrimeRemainderPlaceWeights (zeroAllowance)
open ReducedResidues (forwardTable inverseTable forward_at subst_forwardTable subst_inverseTable
  subst_unitAction)
open TerminalGainSelectedCount (members)
open TerminalNullChoice (subst_deduction)
open TerminalNullChoice.Stage (table level baseShift columnOffset boxOffset)
open Totient (phi)

variable {v : ℕ} {Γ : List (Fm PTm v)}

theorem fee_column_eq {A C E F a c : PTm v} (p J M K B H n r t Q : PTm v)
    (gap : Γ ⊢[PRAAx] entry E a ≐ entry F c) (route : Γ ⊢[PRAAx] entry A a ≐ entry C c) :
    Γ ⊢[PRAAx] inst2 (pB directedMatrix) a (pairT Q (siteData p J M K A B E n r)) ≐
      inst2 (pB directedMatrix) c (pairT Q (siteData p J M K C H F n t)) := by
  ipra_rw [pB_at,pB_at]
  apply sum_congr_bounded
  ipra_enter [_hs] with [gap,route] using [subst_siteData,subst_entry]
  ipra_rw [directed_matrix_at,directed_matrix_at]
  dsimp only [directedCost]
  ipra_rw [gap,route] using [subst_deduction,pw,subst_entry]

/-- The initial exponent contributes the entire factor p^J.
The remaining k columns are exactly the positive unit stride. -/
theorem full_fees (p J M K D n k : PTm v) :
    let E := fullGaps k
    let F := positiveGaps one k
    let A := forwardTable p D E (succ k)
    let C := forwardTable p D F k
    Γ ⊢[PRAAx] directedFees p J M K A (inverseTable p D E (succ k)) E n (succ k) (phi D) ≐
      pw p J * zeroSum M K (entry A zero) n (phi D) +
        directedFees p J M K C (inverseTable p D F k) F n k (phi D) := by
  intro E F A C
  let X := siteData p J M K A (inverseTable p D E (succ k)) E n (succ k)
  let Y := siteData p J M K C (inverseTable p D F k) F n k
  refine (fubini directedMatrix (phi D) (succ k) X).eqTrans
    ((sum_shift _ _ _).eqTrans (congrAdd ?_ (.eqTrans ?_ (fubini directedMatrix (phi D) k Y).eqSymm)))
  · exact zero_column _ _ _ _ _ _ _ _ _ _ _ (full_gap_at k zero (Common.one_le_succ k))
  apply sum_congr_bounded
  ipra_enter [hi] using [X,Y,A,C,E,F,subst_siteData,subst_forwardTable,subst_inverseTable,
    subst_fullGaps,subst_positiveGaps,phi]
  rw [inst2_shiftBody]
  ipra_scope i sh Δ shifting [k,p,D]
  have next := Common.succ_le_succ hi
  have gap := (full_gap_at k' (succ i) next).eqTrans
    ((positive_gap_at one k' i hi).eqTrans (congrSucc (one_mul i))).eqSymm
  apply fee_column_eq _ _ _ _ _ _ _ _ _ _ gap
  ipra_rw [forward_at p' D' (fullGaps k') _ _ next,forward_at p' D' (positiveGaps one k') _ _ hi,
    gap] using [subst_unitAction,subst_negativePower]

theorem full_zero_le {q places x N m h g D : PTm v} (p M j b k : PTm v)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hD : Γ ⊢[PRAAx] le one D) (div : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hn : Γ ⊢[PRAAx] le x N) (rows : Γ ⊢[PRAAx] members q D places) :
    let Q := phi D
    let K := table (residueOrders D q x b) (residueWeights D places x N b) m h j g Q
    let A := forwardTable p D (fullGaps k) (succ k)
    Γ ⊢[PRAAx] le (zeroSum M K (entry A zero) (level m h j) Q)
      (Q*zeroAllowance x N b m (columnOffset m h j g) (boxOffset m h j g)) :=
  (actual_zero_column (E := fullGaps k) (a := zero) (r := succ k) p zero M j b hm hh room hq hD div
    (Common.one_le_succ k) (full_gap_at k zero (Common.one_le_succ k)) hx hn rows).andE₂

#print axioms fee_column_eq
#print axioms full_fees
#print axioms full_zero_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
