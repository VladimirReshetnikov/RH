import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPair

/-! Recover the gauged Fourier mode from the native observation name by a single phase factor independent of its Fourier index. -/

set_option autoImplicit false
set_option maxHeartbeats 395000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRotation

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (B : PTm n) (b : ZT n) :=
  data (phaseOrder (two*B)) (gaugeIndex (two*B) b)

def native (B d : PTm n) (a b i : ZT n) :=
  raw (two*B) d (halfAddress B a) b i

theorem phase_name (B : PTm n) (b : ZT n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] pointCN nameF (phase B b) :=
  name _ _ (order_positive _ (Common.one_le_mul _ _ Common.one_le_two hB))

theorem native_name (B d : PTm n) (a b i : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN modeF (native B d a b i) :=
  mode_name _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

theorem rotate (N d A : PTm n) (g v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF modeF) modeF
      (multiplyData nameF modeF (data (phaseOrder N) g) (mode N d A v))
      (mode N d A (g+v)) := by
  have hP := order_positive N hN
  ipra_name_ring with [name _ g hP,name _ v hP,multiplication _ g v hP,
    radial_name _ A _ (positive N hN) hd] using [modeF,mode,mulData]

theorem twisted_name (B d : PTm n) (a b i : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF modeF) modeF
      (multiplyData nameF modeF (phase B b) (native B d a b i)) (twisted B d a b i) :=
  rotate _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

#print axioms phase_name
#print axioms native_name
#print axioms rotate
#print axioms twisted_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRotation
