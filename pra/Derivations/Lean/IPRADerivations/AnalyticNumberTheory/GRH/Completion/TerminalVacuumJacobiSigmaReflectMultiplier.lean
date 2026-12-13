import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectRadial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodSign

/-! Opposite lattice vectors have the same sigma sign.
Reflecting both the point and the period fixes the full multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectMultiplier

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_neg zabs_congr)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_trans)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate exponentDenominator)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedPhaseAdd (modulus)
open TerminalVacuumJacobiReferenceCharacteristic (sigmaExponent sigma_sign_parity)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier)
open TerminalVacuumJacobiSigmaPeriodNorm (inverse_equiv)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiTransitionName (radialData subst_radialData)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sign_even (u v : ZT n) :
    Γ ⊢[PRAAx] signBit (-u) (-v) ≐ signBit u v := by
  have h := same_residue two (sigmaExponent (-u) (-v)) (sigmaExponent u v) (-(u+v))
    (Common.one_le_two (Γ := Γ)) (by ipra_lc [sigmaExponent])
  exact (sigma_sign_parity (-u) (-v)).eqSymm.eqTrans (h.eqTrans (sigma_sign_parity u v))

theorem factor_even (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent tF tF (factorData N d (-a) (-b)) (factorData N d a b) := by
  have line : Γ ⊢[PRAAx] ZT.eq (realCoordinate (-a) (-b)) (-realCoordinate a b) := by
    ipra_lc [realCoordinate]
  have left := (zabs_congr (ZT.toZ_eq line)).eqTrans (zabs_neg _)
  have right := zabs_neg (Γ := Γ) b
  have same : Γ ⊢[PRAAx] normNumerator d (-a) (-b) ≐ normNumerator d a b :=
    congrAdd (congrMul left left) (congrMul (.eqRefl d) (congrMul right right))
  refine cross_data_congr _ _ _ _ _ _ (.eqRefl _) ?_
    (cross_refl _ _ (factor_name N d (-a) (-b) hN hd))
  unfold factorData
  ipra_congr (radialData (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (exponentDenominator d N),same,.eqRefl d] using [subst_radialData]

theorem multiplier_even (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF multiplierF
      (multiplier N d (-a) (-b) (-u) (-v)) (multiplier N d a b u v) := by
  have gate := modulus _ (sigmaIndex N (-a) (-b) (-u) (-v)) (sigmaIndex N a b u v) (-(u+v))
    (order_positive N hN) (by ipra_lc [sigmaIndex,phaseOrder,sigmaExponent,pairing])
  have radial := inverse_equiv N N d (displace N (-a) (-u)) (displace N (-b) (-v))
    (-displace N a u) (-displace N b v) hN hN hd (by ipra_lc [displace]) (by ipra_lc [displace])
  have dest := cross_trans _ _ _ _ _ _ radial
    (TerminalVacuumJacobiSigmaReflectRadial.even N d (displace N a u) (displace N b v) hN hd)
  ipra_name_ring with [gate,dest,factor_even N d a b hN hd] using [multiplierF,multiplier,phase]

#print axioms sign_even
#print axioms factor_even
#print axioms multiplier_even

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectMultiplier
