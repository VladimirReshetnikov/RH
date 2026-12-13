import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRationalPeriod

/-! Reduce the sigma multiplier to the parity sign and the
Riemann pairing. The signed turn only needs order 2N. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient euclidean)
open LeanProofs.IPRA.Signum (sg)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data modulus multiplication)
open TerminalVacuumJacobiReferenceCharacteristic (sigmaExponent sigma_sign_parity)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaPeriodAngle (turn_equiv)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumThetaCharacteristic (bit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signBit (u v : ZT n) := sg (bit u+bit v)

def angle (N : PTm n) (a b u v : ZT n) :=
  ZT.ofNat N*ZT.ofNat (signBit u v) - pairing a b u v

private theorem divide (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (sigmaExponent u v - ZT.ofNat (signBit u v))
      (ZT.ofNat two*quotient (sigmaExponent u v) two) := by
  have e := (euclidean (Γ := Γ) (sigmaExponent u v) two Common.one_le_two).andE₁
  have h := sigma_sign_parity (Γ := Γ) u v
  ipra_lc [signBit,bit] ZT.toZ_eq e + natEq h

theorem reduced_phase (N : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent phaseF phaseF (phase N a b u v) (data (two*N) (angle N a b u v)) := by
  have hP := Common.one_le_mul _ _ Common.one_le_two hN
  let i := ZT.ofNat N*sigmaExponent u v - pairing a b u v
  let k := quotient (sigmaExponent u v) two
  refine cross_trans _ _ _ _ _ _
    (turn_equiv _ _ _ i (order_positive N hN) hP (by ipra_lc [phaseOrder,sigmaIndex,i])) ?_
  exact modulus _ i _ k hP (by ipra_lc [i,angle,k] (Groth.ι (Q.mk Γ N))*ZT.toZ_eq (divide (Γ := Γ) u v))

theorem phase_split (N : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF phaseF) phaseF
      (multiplyData phaseF phaseF (data two (ZT.ofNat (signBit u v))) (data (two*N) (-pairing a b u v)))
      (phase N a b u v) := by
  let z := ZT.ofNat (signBit u v)
  let w := -pairing a b u v
  have hP := Common.one_le_mul _ _ Common.one_le_two hN
  have scale := turn_equiv two (two*N) z (ZT.ofNat N*z) Common.one_le_two hP (by ipra_lc)
  have shifted := multiplication _ (ZT.ofNat N*z) w hP
  have reduce := reduced_phase N a b u v hN
  refine cross_trans _ _ _ _ _ _ ?_ (GaussianNameEquivalence.cross_symm _ _ _ _ reduce)
  refine cross_trans _ _ _ _ _ _ ?_ shifted
  ipra_name_ring with [scale,TerminalVacuumJacobiNamedPhaseAdd.name _ w hP]
    using [phaseF,TerminalVacuumJacobiNamedPhaseAdd.mulData,z,w]

#print axioms reduced_phase
#print axioms phase_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodSign
