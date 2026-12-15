import IPRADerivations.Combinatorics.Multinomial.WeightedDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleMixed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetUsage

/-! Charge every monomial of the substituted coupling by its actual exponents, using one common table for the two rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial (pure_charge)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairGrades (p F S H e X Y N j m l V D I C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    gradedEquations (Syn.shift p) (Syn.shift V) (Syn.shift D) (Syn.shift I)
      (pw (Syn.shift p) (Syn.shift e) * entry (Syn.shift C) (var 0) +
        entry (Syn.shift C) (Syn.shift j))
      (entry (liftPairing (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift e)
        (Syn.shift X) (Syn.shift Y) (var 0) (Syn.shift j) (Syn.shift m)) (Syn.shift l)))
ipra_subst pairGrades [Syn.subst_shift,Syn.shift_subst,subst_gradedEquations,subst_entry,subst_liftPairing]

theorem pair_grade_at (p F S H e X Y N j m l V D I C i : PTm n)
    (h : Γ ⊢[PRAAx] pairGrades p F S H e X Y N j m l V D I C)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] gradedEquations p V D I (pw p e * entry C i + entry C j)
      (entry (liftPairing p F S H e X Y i j m) l) := by
  ipra_elim h at i with [hi] using [pairGrades,subst_gradedEquations,subst_entry,subst_liftPairing]

theorem weighted_coupling (p F S H e A X Y N j m l V D I C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D) (hl : Γ ⊢[PRAAx] lt l F)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pairGrades p F S H e X Y N j m l V D I C) :
    Γ ⊢[PRAAx] gradedEquations p V D I (TerminalJetChain.charge C A N + entry C j)
      (entry (couplingCoefficient p F S H A X Y N j m) l) := by
  refine scale_coupling _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI hl degree ?_
  unfold pureGrades
  ipra_enter [hi,a] with [h] using [subst_pairGrades,subst_pureAt,subst_gradedEquations,
    TerminalJetChain.subst_charge,subst_entry,subst_liftPairing]
  ipra_rw [pure_charge (Syn.shift C) _ _ _ _ a] using [subst_gradedEquations]
  exact pair_grade_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hi

#print axioms pair_grade_at
#print axioms weighted_coupling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
