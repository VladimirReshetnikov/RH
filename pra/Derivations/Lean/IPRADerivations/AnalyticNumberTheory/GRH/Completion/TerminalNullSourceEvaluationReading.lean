import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridReadings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTarget

/-! Read the source weights directly from the coefficient table used by the vector-grid comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (family words width active)
open TerminalFillingPolynomialProduct (fillingHorizon subst_fillingHorizon)
open TerminalJetDivisibility (subst_coefficient)
open VectorGrid (naturalTable readings readings_at natural_at read_row)
open VectorJet (subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)}

def fillings (T D Q : PTm 1) : PTm 2 := entry (inst1 (family T D Q) (var 1)) (var 0)

theorem fillings_at (T D Q w : PTm 1) :
    inst2 (fillings T D Q) w (var 0) = entry (family T D Q) w := by
  simp only [fillings,inst2,subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]

def sourceRows (A : PTm 2) (p k r d J z : PTm 1) :=
  readings (naturalTable p k (fillingMatrix A r d)) J z

theorem reading_coefficients (A : PTm 2) (p k r d J w : PTm 1) :
    Δ ⊢[PRAAx] coefficients (rowB (naturalTable p k (fillingMatrix A r d)))
      (pairT w (var 0)) p k (inst2 A w (var 0)) r d J := by
  unfold coefficients
  ipra_enter [_hj] using [subst_pairT,subst_inst2,subst_coefficient,subst_residue]
  refine (read_row _ _ _ _).eqTrans ?_
  rw [natural_at,filling_matrix_at]
  simp only [MinorLift.substitute_slot]
  exact .eqRefl _

theorem source_weight (p k T D Q d J z w : PTm 1) (hp : Δ ⊢[PRAAx] prime p)
    (h : Δ ⊢[PRAAx] setup T D Q) (ok : Δ ⊢[PRAAx] MinorSite.valid D Q)
    (hw : Δ ⊢[PRAAx] lt w (words D Q))
    (fit : Δ ⊢[PRAAx] retainedFits Q (retainedBase D Q) D w)
    (wide : Δ ⊢[PRAAx] le (commonWidth (fillings T D Q) (width D Q) d (words D Q)) J) :
    Δ ⊢[PRAAx] qAgrees p k
      (visibleNat (inst2 (sourceRows (fillings T D Q) p k (width D Q) d J z) w (var 0)))
      (MinorSite.wordWeight (active T D Q (succ d) (visibleNat z)) D Q (retainedBase D Q) w) := by
  have cover := le_trans (width_covered (fillings T D Q) (width D Q) d (words D Q) w hw) wide
  have coeff := reading_coefficients (Δ := Δ) (fillings T D Q) p k (width D Q) d J w
  rw [fillings_at] at cover coeff
  unfold sourceRows
  rw [readings_at,slot_inst,slot_inst]
  exact q_agree_symm hp (retained _ _ p k T D Q d J z w hp h ok hw fit cover coeff)

#print axioms fillings_at
#print axioms reading_coefficients
#print axioms source_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
