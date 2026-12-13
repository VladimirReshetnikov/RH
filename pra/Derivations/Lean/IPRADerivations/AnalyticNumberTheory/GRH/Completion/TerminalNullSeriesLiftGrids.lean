import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftIndex

/-! Both tables come from one table of indices. The source and
partner use the actual replayed directions of the family. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (coefficients scales)
open RationalDeterminantPrimeIntegral (integral)

open TerminalFillingKronecker (labelRange)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def gradeGrid (D I F T m N : PTm 1) :=
  directionTable (indexedGrade (twoShifts a.p) (twoShifts a.degree) (twoShifts a.S) (twoShifts a.m) (twoShifts a.J)
      (twoShifts a.N) (twoShifts a.directions) (twoShifts a.marks) (twoShifts a.counts)
      (twoShifts a.forward) (twoShifts a.inverse) (twoShifts a.edges) (twoShifts a.r)
      (entry (twoShifts F) (var 0)) (tableItem (twoShifts T) (var 0) (var 1)) (twoShifts D) (twoShifts I)) m N (var 0)

theorem grade_grid_at {Γ : List (Fm PTm 1)} (D I F T m N b z : PTm 1)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N)) :
    Γ ⊢[PRAAx] tableItem (a.gradeGrid D I F T m N) b z ≐
      indexedGrade a.p a.degree a.S a.m a.J a.N
        a.directions a.marks a.counts a.forward a.inverse a.edges a.r
        (entry F b) (tableItem T b z) D I := by
  refine (direction_table_at _ _ _ _ _ _ hb hz).eqTrans ?_
  rw [inst3,subst_indexedGrade]
  simp only [subst_tableItem,subst_entry,read_two_shifts,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _


def pairingGrid (P F T m N : PTm 1) :=
  directionTable (indexedPairing (twoShifts a.p) (twoShifts a.degree) (twoShifts a.S) (twoShifts (succ P)) (twoShifts a.m) (twoShifts a.J)
      (twoShifts a.N) (twoShifts a.directions) (twoShifts a.marks) (twoShifts a.counts)
      (twoShifts a.forward) (twoShifts a.inverse) (twoShifts a.edges) (twoShifts a.r)
      (entry (twoShifts F) (var 0)) (tableItem (twoShifts T) (var 0) (var 1))) m N (var 0)

theorem pairing_grid_at {Γ : List (Fm PTm 1)} (P F T m N b z : PTm 1)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N)) :
    Γ ⊢[PRAAx] tableItem (a.pairingGrid P F T m N) b z ≐
      indexedPairing a.p a.degree a.S (succ P) a.m a.J a.N
        a.directions a.marks a.counts a.forward a.inverse a.edges a.r
        (entry F b) (tableItem T b z) := by
  refine (direction_table_at _ _ _ _ _ _ hb hz).eqTrans ?_
  rw [inst3,subst_indexedPairing]
  simp only [subst_tableItem,subst_entry,read_two_shifts,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms grade_grid_at
#print axioms pairing_grid_at

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
