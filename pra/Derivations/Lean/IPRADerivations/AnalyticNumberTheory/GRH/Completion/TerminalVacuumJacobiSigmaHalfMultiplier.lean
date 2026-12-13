import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaOdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriod

/-! The period −1 sends −t to t, with t = −1/2. Its
multiplier is exactly −1 there, by oddness and the explicit unit at t. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfMultiplier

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
open TerminalVacuumJacobiSigmaOdd (sigma_odd)
open TerminalVacuumJacobiSigmaHalfUnit (reciprocal_name half_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero
local notation "l" => (-ZT.ofNat one)

def mu (B d : PTm n) (a b : ZT n) := multiplier (two*B) d a b l o

theorem mu_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN multiplierF (mu B d a b) :=
  multiplier_name _ _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

theorem move (B d H : PTm n) (a b x : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hx : Γ ⊢[PRAAx] ZT.eq (displace (two*B) a l) x) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF sigmaF) sigmaF
      (multiplyData multiplierF sigmaF (mu B d a b) (sigma B d H a b)) (sigma B d H x b) :=
  cross_trans _ _ _ _ _ _ (sigma_period B d H a b l o hB hd)
    (sigma_congr B d H _ _ _ _ hB hd hx (by ipra_lc [displace]))

theorem fixed_sign (B d z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF (negativeF oneF)
      (mu B d (-halfPoint B) o) (negativeData z) := by
  let t := halfPoint B
  have shift := move B d one (-t) o t hB hd (by ipra_lc [displace,t,halfPoint])
  have flip := cross_trans _ _ _ _ _ _ (sigma_congr B d one (-t) o (-t) (-o) hB hd (by ipra_lc) (by ipra_lc))
    (sigma_odd B d one t o hB hd)
  ipra_name_ring with [mu_name B d (-t) o hB hd,shift,flip,
    sigma_name B d one t o hB hd,reciprocal_name B d one hB hd,half_unit B d one z hB hd] using [t]

#print axioms mu_name
#print axioms move
#print axioms fixed_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfMultiplier
