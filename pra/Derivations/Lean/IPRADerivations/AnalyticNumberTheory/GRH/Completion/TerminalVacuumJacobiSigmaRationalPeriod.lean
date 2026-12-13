import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeLaw

/-! Source, destination and multiplier can each be read on a
different mesh. Their positivity and the cross-multiplied coordinate
identities suffice for the transport formula. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRationalPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_trans cross_symm)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name)
open TerminalVacuumJacobiSigmaPeriodPoint (multiplier_equiv)
open TerminalVacuumJacobiSigmaRationalPoint (sigma_equiv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_period (B C D d H L : PTm n) (a b r s x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*a) (ZT.ofNat B*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*b) (ZT.ofNat B*s))
    (ex : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat D*displace (two*B) a u) (ZT.ofNat B*x))
    (ey : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat D*displace (two*B) b v) (ZT.ofNat B*y)) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF sigmaF) sigmaF
      (multiplyData multiplierF sigmaF (multiplier (two*C) d r s u v) (sigma B d H a b))
      (sigma D d L x y) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hM := Common.one_le_mul _ _ Common.one_le_two hC
  have eq := multiplier_equiv (two*B) (two*C) d a b r s u v hN hM hd
    (by ipra_lc 2*ZT.toZ_eq ea) (by ipra_lc 2*ZT.toZ_eq eb)
  have hx := sigma_name B d H a b hB hd
  have move := multiply_equivalent multiplierF multiplierF sigmaF sigmaF _ _ _ _
    (multiplier_name _ d r s u v hM hd) (multiplier_name _ d a b u v hN hd) hx hx
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ eq)) (cross_to_diagonal _ _ _ _ (cross_refl _ _ hx))
  have dest := sigma_equiv B D d H L _ _ x y hB hD hd hH hL ex ey
  exact cross_trans _ _ _ _ _ _ move (cross_trans _ _ _ _ _ _ (sigma_period B d H a b u v hB hd) dest)

#print axioms rational_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRationalPeriod
