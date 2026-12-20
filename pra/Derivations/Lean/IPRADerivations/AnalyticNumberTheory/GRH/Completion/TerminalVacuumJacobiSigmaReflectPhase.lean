import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodAngle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectJacobi
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectHalfTurn

/-! Cancellation of the reflected Jacobi multiplier with the change of
gauge leaves a single negative sign, independently of the address. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectPhase

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData oneF)
open TerminalVacuumJacobiLatticeLaw (multiplierIndex characteristic)
open TerminalVacuumJacobiNamedPhaseAdd (data mulData name multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (gaugeIndex)
open TerminalVacuumJacobiSigmaPeriodAngle (turn_equiv)
open TerminalVacuumJacobiSigmaReflectHalfTurn (half_turn)
open TerminalVacuumJacobiSigmaReflectJacobi (correction)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def antipode (N : PTm n) := ZT.ofNat (num 8*(N*N))

theorem negative_unit (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF (negativeF oneF)
      (data (phaseOrder N) (antipode N)) (negativeData zero) :=
  cross_trans _ _ _ _ _ _ (turn_equiv (phaseOrder N) two (antipode N) (ZT.ofNat one) (order_positive N hN) Common.one_le_two
    (by ipra_lc [phaseOrder,antipode])) half_turn

theorem reflected_phase (N : PTm n) (x b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) (negativeF nameF)
      (mulData (phaseOrder N) (gaugeIndex N (-b)) (correction N x b))
      (negativeData (data (phaseOrder N) (gaugeIndex N b))) := by
  let P := phaseOrder N
  let A := gaugeIndex N (-b)
  let B := correction N x b
  let C := antipode N
  let D := gaugeIndex N b
  have hP := order_positive N hN
  have eq := modulus P (A+B) (C+D) (ZT.ofNat zero) hP
    (by ipra_lc [A,B,C,D,gaugeIndex,correction,antipode,multiplierIndex,characteristic,pairing])
  have move := cross_trans _ _ _ _ _ _ (multiplication P A B hP)
    (cross_trans _ _ _ _ _ _ eq (cross_symm _ _ _ _ (multiplication P C D hP)))
  refine cross_trans _ _ _ _ _ _ move ?_
  dsimp only [P,C,D]
  ipra_name_ring with [negative_unit N hN,name (phaseOrder N) (gaugeIndex N b) hP] using [mulData]

#print axioms negative_unit
#print axioms reflected_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectPhase
