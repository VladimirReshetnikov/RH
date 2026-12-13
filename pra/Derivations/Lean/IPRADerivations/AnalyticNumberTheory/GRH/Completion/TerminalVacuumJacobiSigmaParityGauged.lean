import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityExchange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRotation

/-! Factor a common phase out of the two ungauged sample names, independent of both Fourier indices. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityGauged

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData multiplication)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaParityIndex (column twist)
open TerminalVacuumJacobiSigmaParityWaves (modeF mode mode_name pairF positive)
open TerminalVacuumJacobiSigmaParityRaw (raw)
open TerminalVacuumJacobiSigmaParityPair (twisted product frequencyTerm)
open TerminalVacuumJacobiSummand (phaseOrder phaseIndex order_positive)
open TerminalVacuumJacobiTransitionName (radial_name)
open TerminalVacuumJacobiSigmaParityRotation (phase native phase_name native_name twisted_name)
open TerminalVacuumJacobiSigmaParityNative (nativePair pair_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarF := multiplyF nameF nameF
def scalar (B : PTm n) (b s : ZT n) :=
  multiplyData nameF nameF (phase B (b+s)) (phase B (b-s))

def basePair (B d : PTm n) (a b r s i j : ZT n) :=
  nativePair (two*B) d (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s) i j

theorem scalar_name (B : PTm n) (b s : ZT n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] pointCN scalarF (scalar B b s) :=
  multiply_fast _ _ _ _ (phase_name B _ hB) (phase_name B _ hB)

theorem base_name (B d : PTm n) (a b r s i j : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN pairF (basePair B d a b r s i j) :=
  pair_name _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd


theorem factor (B d : PTm n) (a b r s i j : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF pairF) pairF
      (multiplyData scalarF pairF (scalar B b s) (basePair B d a b r s i j))
      (product B d a b r s i j) := by
  have first := TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _ (phase_name B (b+s) hB) (phase_name B (b-s) hB)
    (native_name B d (a+r) (b+s) i hB hd) (native_name B d (a-r) (b-s) j hB hd)
  have last := NameTactics.multiply_cross (twisted_name B d (a+r) (b+s) i hB hd)
    (twisted_name B d (a-r) (b-s) j hB hd)
  exact cross_trans _ _ _ _ _ _ first last

#print axioms scalar_name
#print axioms base_name
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityGauged
