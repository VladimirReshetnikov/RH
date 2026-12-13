import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPowered

/-! Read the scaled coordinate used as the exact divisor of a gamma term. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledTable (p Z C N m : PTm 1) :=
  directionTable (pw (twoShifts p) (tableItem (twoShifts C) (var 0) (var 1)) *
    tableItem (twoShifts Z) (var 0) (var 1)) m N (var 0)

theorem scaled_table_at {Δ : List (Fm PTm 1)} (p Z C N m b z : PTm 1)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N)) :
    Δ ⊢[PRAAx] tableItem (scaledTable p Z C N m) b z ≐ pw p (tableItem C b z) * tableItem Z b z := by
  refine (direction_table_at _ _ _ _ _ _ hb hz).eqTrans ?_
  rw [inst3]
  simp only [PTm.subst_mul,pw,subst_ap2,subst_tableItem,read_two_shifts,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms scaled_table_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
