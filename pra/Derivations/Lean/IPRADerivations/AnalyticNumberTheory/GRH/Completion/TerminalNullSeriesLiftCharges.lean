import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftClaim

/-! Tabulate the charge and quotient using only the supplied pairings
and the coefficients being expanded. -/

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
open RationalNormalForm (wellFormed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargeGrid (p Z A N m : PTm 1) :=
  directionTable (spare (twoShifts p) (tableItem (twoShifts Z) (var 0) (var 1))
    (tableItem (twoShifts A) (var 0) (var 1))) m N (var 0)

theorem charge_grid_at {Δ : List (Fm PTm 1)} (p Z A N m b z : PTm 1)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N)) :
    Δ ⊢[PRAAx] tableItem (chargeGrid p Z A N m) b z ≐ spare p (tableItem Z b z) (tableItem A b z) := by
  refine (direction_table_at _ _ _ _ _ _ hb hz).eqTrans ?_
  rw [inst3]
  simp only [subst_spare,subst_tableItem,read_two_shifts,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem budget_claim {Δ : List (Fm PTm 1)} (p V D I N A B m G Z b z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (ha : Δ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N))
    (form : Δ ⊢[PRAAx] wellFormed (tableItem A b z))
    (fit : Δ ⊢[PRAAx] budgetFits p V D I (tableItem G b z) (tableItem Z b z) (tableItem A b z)) :
    Δ ⊢[PRAAx] inputClaim p V D I A G Z (chargeGrid p Z A N m)
      (unitTable A (scaledTable p Z (chargeGrid p Z A N m) N m) N m) b z := by
  apply priced_input_claim p V D I N A B m G Z _ b z hp ha hb hz form
  unfold priceFits
  ipra_rw [charge_grid_at p Z A N m b z hb hz] using
    [FactorVector.subst_val,Foundations.GapDecision.subst_zabs,RationalSupMetric.subst_numeratorOf]
  exact budget_pays _ _ _ _ _ _ _ hp fit

#print axioms charge_grid_at
#print axioms budget_claim

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
