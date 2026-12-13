import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarMidpoint

/-! The factors of the two columns multiply to the negative
of the joint half-shift multiplier. This also determines the sign
of the determinant under simultaneous translation. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (oneF negativeF negativeData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name move fixed_sign)
open TerminalVacuumJacobiSigmaPolarMidpoint (equal_sums)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero
local notation "l" => (-ZT.ofNat one)

theorem product (B d : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF multiplierF) (negativeF multiplierF)
      (multiplyData multiplierF multiplierF (mu B d (a-halfPoint B) b) (mu B d r s))
      (negativeData (mu B d (a+r) (b+s))) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have same := equal_sums (two*B) d (a-halfPoint B) b r s (a+r) (b+s) (-halfPoint B) o l o hN hd
    (by ipra_lc) (by ipra_lc)
  refine cross_trans _ _ _ _ _ _ same ?_
  ipra_name_ring with [fixed_sign B d zero hB hd,mu_name B d (a+r) (b+s) hB hd] using [mu]

theorem reverse_product (B d : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF multiplierF) (negativeF multiplierF)
      (multiplyData multiplierF multiplierF (mu B d (r-halfPoint B) s) (mu B d a b))
      (negativeData (mu B d (a+r) (b+s))) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have same := equal_sums (two*B) d (r-halfPoint B) s a b (a-halfPoint B) b r s l o hN hd
    (by ipra_lc) (by ipra_lc)
  exact cross_trans _ _ _ _ _ _ same (product B d a b r s hB hd)

#print axioms product
#print axioms reverse_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfFactor
