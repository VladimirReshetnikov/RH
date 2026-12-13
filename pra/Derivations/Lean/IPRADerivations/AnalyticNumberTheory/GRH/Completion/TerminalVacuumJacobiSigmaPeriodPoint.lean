import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodAngle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodNorm

/-! Both directions of the sigma transport depend only on the
rational point, even where the section vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodPoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaPeriodAngle (phase_equiv turn_equiv)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier undo)
open TerminalVacuumJacobiSigmaPeriodNorm (factor_equiv inverse_equiv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pair_equiv (f g : PR 2) (x y u v : PTm n)
    (first : Γ ⊢[PRAAx] crossEquivalent f f x y) (second : Γ ⊢[PRAAx] crossEquivalent g g u v) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) (multiplyF f g) (multiplyData f g x u) (multiplyData f g y v) := by
  ipra_name_ring with [first,second]

theorem displace_equiv (N M : PTm n) (a r u : ZT n)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*displace N a u) (ZT.ofNat N*displace M r u) := by
  ipra_lc [displace] ZT.toZ_eq ea

theorem multiplier_equiv (N M d : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF multiplierF
      (multiplier N d a b u v) (multiplier M d r s u v) := by
  have src := factor_equiv N M d a b r s hN hM hd ea eb
  have dst := inverse_equiv N M d _ _ _ _ hN hM hd (displace_equiv N M a r u ea) (displace_equiv N M b s v eb)
  have turn := phase_equiv N M a b r s u v hN hM ea eb
  exact pair_equiv _ _ _ _ _ _ turn (pair_equiv _ _ _ _ _ _ dst src)

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem undo_equiv (N M d : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF multiplierF (undo N d a b u v) (undo M d r s u v) := by
  have src := inverse_equiv N M d a b r s hN hM hd ea eb
  have dst := factor_equiv N M d _ _ _ _ hN hM hd (displace_equiv N M a r u ea) (displace_equiv N M b s v eb)
  have turn : Γ ⊢[PRAAx] crossEquivalent nameF nameF
      (data (phaseOrder N) (-sigmaIndex N a b u v)) (data (phaseOrder M) (-sigmaIndex M r s u v)) := by
    apply turn_equiv _ _ _ _ (order_positive _ hN) (order_positive _ hM)
    ipra_lc [phaseOrder,sigmaIndex,pairing] (128*𝔞 N*𝔞 M*ZT.toZ Γ v)*ZT.toZ_eq ea-
      (128*𝔞 N*𝔞 M*ZT.toZ Γ u)*ZT.toZ_eq eb
  exact pair_equiv _ _ _ _ _ _ turn (pair_equiv _ _ _ _ _ _ src dst)

#print axioms displace_equiv
#print axioms multiplier_equiv
#print axioms undo_equiv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodPoint
