import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceProduct

/-! Every determinant word uses each column scale exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData factor_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledColumn (w : PTm 2) (q F z A B h j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    scaledCoordinates (Syn.shift q) (Syn.shift F) (inst2 w (Syn.shift j) (Syn.shift z))
      (cell (Syn.shift A) (var 0) (Syn.shift j)) (cell (Syn.shift B) (var 0) (Syn.shift j)))
ipra_subst scaledColumn [Syn.subst_shift,Syn.shift_subst,subst_scaledCoordinates,subst_cell,subst_inst2]

def scaledColumns (w : PTm 2) (q F z A B h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ scaledColumn w (Syn.shift q) (Syn.shift F)
    (Syn.shift z) (Syn.shift A) (Syn.shift B) (Syn.shift h) (var 0))
ipra_subst scaledColumns [Syn.subst_shift,Syn.shift_subst,subst_scaledColumn]

theorem scaled_at (w : PTm 2) (q F z A B h i j : PTm n)
    (cols : Γ ⊢[PRAAx] scaledColumns w q F z A B h)
    (hj : Γ ⊢[PRAAx] lt j h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] scaledCoordinates q F (inst2 w j z) (cell A i j) (cell B i j) := by
  have c : Γ ⊢[PRAAx] scaledColumn w q F z A B h j := by
    ipra_elim cols at j with [hj] using [scaledColumns,subst_scaledColumn]
  ipra_elim c at i with [hi] using [scaledColumn,subst_scaledCoordinates,subst_inst2,subst_cell]

theorem factors (w : PTm 2) (p F H z A B h u : PTm n)
    (cols : Γ ⊢[PRAAx] scaledColumns w (pw p (succ H)) F z A B h) :
    Γ ⊢[PRAAx] factorScales factorBody factorBody w p F H (factorData A h u) (factorData B h u) z h := by
  unfold factorScales
  ipra_enter [hj] with [cols] using [subst_scaledCoordinates,subst_inst2,subst_factorData,
    subst_scaledColumns]
  ipra_rw [factor_body_at,factor_body_at] using [subst_scaledCoordinates]
  exact scaled_at w _ _ _ _ _ _ _ _ cols hj (digit_bound _ _ _ hj)

#print axioms scaled_at
#print axioms factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
