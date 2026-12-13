import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeMultiplier

/-! At a lattice zero the inhomogeneous derivative term drops
out. The slope is transported by the unmodified multiplier, and
its Hermitian normalization is the parity sign. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeCovariance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data name)
open TerminalVacuumJacobiSigmaPeriodCocycle (cocycle)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaSlopeMultiplier (at_zero)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem translate (N d : PTm n) (u v x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF valueF multiplierF) valueF
      (multiplyData valueF multiplierF (value d u v) (multiplier N d (displace N o u) (displace N o v) x y))
      (value d (u+x) (v+y)) := by
  refine cross_trans _ _ _ _ _ _ ?_ (cross_symm _ _ _ _ (at_zero N d (u+x) (v+y) hN hd))
  refine cross_trans _ _ _ _ _ _ ?_ (cocycle N d o o u v x y hN hd)
  ipra_name_ring with [at_zero N d u v hN hd,
    multiplier_name N d (displace N o u) (displace N o v) x y hN hd]

theorem weighted (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF valueF) phaseF
      (multiplyData tF valueF (factorData one d u v) (value d u v)) (data two (ZT.ofNat (signBit u v))) := by
  ipra_name_ring with [name _ (ZT.ofNat (signBit u v)) Common.one_le_two,
    factor_name one d u v (le_refl _) hd,inverse_name one d u v (le_refl _) hd,
    inverse_pair one d u v (le_refl _) hd] using [valueF,value,phaseF]

#print axioms translate
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeCovariance
