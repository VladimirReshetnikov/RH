import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityFour
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarInverse

/-! The two Hermitian inverse factors separate by address, while an exact product shuffle recovers the two twisted Jacobi values. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCandidate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (multiply_associative multiply_commutative)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name at_name)
open TerminalVacuumJacobiSigmaParityRotation (phase_name)
open TerminalVacuumJacobiSigmaParityExchange (exchange)
open TerminalVacuumJacobiSigmaName (candidateF candidateData candidate_name twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name)
open TerminalVacuumJacobiSigmaPolarInverse (dualF dualData inverses)
local notation "PF" => TerminalVacuumJacobiSigmaParityBalance.prodF
local notation "mulName" => TerminalVacuumJacobiSigmaParityBalance.prod

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (B d : PTm n) (a b : ZT n) :=
  dualData (two*B) d a b a b

def weighted (B d : PTm n) (a b r s : ZT n) :=
  multiplyData (PF dualF) fixedF (mulName dualF (weight B d a b) (weight B d r s)) (fixed B d a b r s)

theorem weight_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN dualF (weight B d a b) := by
  have z := inverse_name (two*B) d a b (Common.one_le_mul _ _ Common.one_le_two hB) hd
  exact multiply_fast _ _ _ _ z z

theorem twisted_pair (B d : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent fixedF (PF twistedF) (fixed B d a b r s)
      (mulName twistedF (twistedData B d (a+r) (b+s)) (twistedData B d (a-r) (b-s))) :=
  TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _
    (phase_name B (b+s) hB) (phase_name B (b-s) hB)
    (at_name B d (a+r) (b+s) hB hd) (at_name B d (a-r) (b-s) hB hd)

theorem candidate_pair (B d : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (PF dualF) fixedF) (PF candidateF)
      (weighted B d a b r s)
      (mulName candidateF (candidateData B d (a+r) (b+s)) (candidateData B d (a-r) (b-s))) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have w := cross_symm _ _ _ _ (inverses (two*B) d a b r s hN hd)
  have start := NameTactics.multiply_cross w (twisted_pair B d a b r s hB hd)
  exact cross_trans _ _ _ _ _ _ start (TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _
    (inverse_name _ _ (a+r) (b+s) hN hd) (inverse_name _ _ (a-r) (b-s) hN hd)
    (twisted_name _ _ (a+r) (b+s) hB hd) (twisted_name _ _ (a-r) (b-s) hB hd))

#print axioms weight_name
#print axioms twisted_pair
#print axioms candidate_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCandidate
