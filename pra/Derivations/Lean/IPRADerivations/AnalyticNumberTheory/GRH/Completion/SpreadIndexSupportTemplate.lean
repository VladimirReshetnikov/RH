import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaAssemble
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBands
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaSupports

/-! # One action test per class

In the assembled address table, the first packet contributes its
action and projection. Its original support vector is immaterial.
Every auxiliary test transfers without changing its weight. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalGraphColumns (changeTable subst_changeTable)
open RationalIntegralColumns (weightedTail subst_weightedTail)
open TerminalThetaPolynomial (group response assemble subst_assemble assemble_shared assemble_supports
  assemble_auxiliary selected_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g L m P c N k G X r U V B l : PTm n}

def templates (p a g L m P c N G X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    primaryAction (Syn.shift p) (Syn.shift a) (Syn.shift g) (Syn.shift L) (Syn.shift m)
      (cell (Syn.shift P) (var 0) zero) (Syn.shift N) (Syn.shift G) (Syn.shift X))

ipra_subst templates [subst_primaryAction,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem action_of_template (h : Γ ⊢[PRAAx] fstT U ≐ fstT V)
    (e : Γ ⊢[PRAAx] group U ≐ group V)
    (src : Γ ⊢[PRAAx] primaryAction p a g L m V N G X) :
    Γ ⊢[PRAAx] primaryAction p a g L m U N G X := by
  refine .andI ?_ ?_
  · ipra_rw [e] using [subst_tableBounds]
    exact src.andE₁
  · ipra_enter [hi] with [h] using [subst_tableBounds,TerminalThetaPolynomial.subst_response]
    unfold response
    ipra_rw [entry_congr h (.eqRefl (var 0))] using [subst_tableBounds]
    exact src.andE₂.allOpen.wk.impE hi

theorem assembled_supports {f : PTm 3} (hk : Γ ⊢[PRAAx] le one r)
    (hr : Γ ⊢[PRAAx] le r k) (src : Γ ⊢[PRAAx] templates p a g L m P c N G X)
    (bound : Γ ⊢[PRAAx] weightedTail p b
      (changeTable (coefficients L m (table f X r V) X r) B X r l (pred m)) X zero l (pred m)) :
    Γ ⊢[PRAAx] supportTests p a b g L m (assemble P (table f X r V) c k X r) c N G X B r l := by
  unfold supportTests
  ipra_enter [ht] with [hk,hr,bound] using [subst_supportTest,subst_assemble,subst_table,
    subst_weightedTail,subst_changeTable,subst_coefficients]
  ipra_scope t sh Δ shifting [P,V,X,r]
  have e := selected_parts P' (table f X' r' V') X' ht hr hk
  refine .andI (assemble_shared _ _ _ ht hr) (.andI ?_ ?_)
  · exact action_of_template e.andE₁ e.andE₂.andE₁ (src.allOpen.wk.impE ht)
  · ipra_rw [assemble_supports f P' V' X' ht hr] using [subst_weightedTail,subst_changeTable,
      subst_coefficients]
    exact bound

theorem assembled_auxiliary (U X : PTm n)
    (src : Γ ⊢[PRAAx] auxiliaryBand p a g L m P c N k G r) :
    Γ ⊢[PRAAx] auxiliaryBand p a g L m (assemble P U c k X r) c N k G r := by
  unfold auxiliaryBand auxiliaryRow
  ipra_enter [ht,hj,low] with [src] using [subst_auxiliaryBand,subst_auxiliaryBounds,subst_assemble,subst_cell]
  ipra_rw [assemble_auxiliary _ _ _ ht hj low] using [subst_auxiliaryBounds]
  ipra_specialize src at (var 1) as row with [ht] using [auxiliaryBand,subst_auxiliaryRow]
  ipra_elim row at (var 0) with [hj,low] using [auxiliaryRow,subst_auxiliaryBounds,subst_cell]

#print axioms assembled_supports
#print axioms assembled_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
