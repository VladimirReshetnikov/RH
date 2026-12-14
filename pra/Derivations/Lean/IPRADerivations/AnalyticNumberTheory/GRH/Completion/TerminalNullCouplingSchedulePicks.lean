import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductDegrees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected

/-! An edge label is constant across all occurrences in its powered block. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

def scheduledRow (p A J T i : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (entry (Syn.shift J) (Syn.shift i))) ⟶
    atomE (occurrence (Syn.shift T) (Syn.shift i) (var 0)) ≐ entry (Syn.shift A) (Syn.shift i))
ipra_subst scheduledRow [Syn.subst_shift,Syn.shift_subst,subst_atomE,subst_occurrence,subst_entry]

def scheduled (p A J T L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    scheduledRow (Syn.shift p) (Syn.shift A) (Syn.shift J) (Syn.shift T) (var 0))
ipra_subst scheduled [Syn.subst_shift,Syn.shift_subst,subst_scheduledRow]

theorem scheduled_at (p A J T L i v : PTm n)
    (h : Γ ⊢[PRAAx] scheduled p A J T L) (hi : Γ ⊢[PRAAx] lt i L)
    (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] atomE (occurrence T i v) ≐ entry A i := by
  have row : Γ ⊢[PRAAx] scheduledRow p A J T i := by
    ipra_elim h at i with [hi] using [scheduled,subst_scheduledRow]
  ipra_elim row at v with [hv] using [scheduledRow,subst_atomE,subst_occurrence,subst_entry]

#print axioms scheduled_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
