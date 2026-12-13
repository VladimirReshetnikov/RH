import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodTurns

/-! The opposite translates of a rational CM point give the
parallelogram identity for its Hermitian numerator. Their two
phase indices add to exactly twice the central phase index. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolar

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate realPair)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (multiplication modulus)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (order_positive)
open TerminalVacuumPeriodPhase (pairing)
open private norm_sq from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parallelogram (d : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] normNumerator d (a+r) (b+s)+normNumerator d (a-r) (b-s) ≐
      (normNumerator d a b+normNumerator d a b)+(normNumerator d r s+normNumerator d r s) := by
  ipra_lc [realPair,realCoordinate]
    ZT.toZ_eq (norm_sq (Γ := Γ) d (a+r) (b+s))+ZT.toZ_eq (norm_sq (Γ := Γ) d (a-r) (b-s))-
      2*ZT.toZ_eq (norm_sq (Γ := Γ) d a b)-2*ZT.toZ_eq (norm_sq (Γ := Γ) d r s)

theorem phases (N : PTm n) (a b r s u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    let F := multiplyF phaseF phaseF
    Γ ⊢[PRAAx] crossEquivalent F F
      (multiplyData phaseF phaseF (phase N (a+r) (b+s) u v) (phase N (a-r) (b-s) u v))
      (multiplyData phaseF phaseF (phase N a b u v) (phase N a b u v)) := by
  intro F
  have hP := order_positive N hN
  let i := sigmaIndex N (a+r) (b+s) u v
  let j := sigmaIndex N (a-r) (b-s) u v
  let k := sigmaIndex N a b u v
  have mid := modulus _ (i+j) (k+k) (ZT.ofNat zero) hP (by ipra_lc [i,j,k,sigmaIndex,pairing])
  exact cross_trans _ _ _ _ _ _ (multiplication _ i j hP)
    (cross_trans _ _ _ _ _ _ mid (cross_symm _ _ _ _ (multiplication _ k k hP)))

#print axioms parallelogram
#print axioms phases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolar
