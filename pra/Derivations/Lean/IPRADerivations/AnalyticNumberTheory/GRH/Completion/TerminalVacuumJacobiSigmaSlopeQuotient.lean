import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeValue

/-! At a lattice zero divide the translated sigma value by
the original displacement, keeping the grid and the native
reciprocal unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaChartIdentity (stepF stepData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name)
open TerminalVacuumJacobiSigmaSlopeValue (dualF dual dual_name)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF quotient)
open TerminalVacuumJacobiSignedGeometry (size)
open private step_name from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnweightedRatio

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shifted (m d H : PTm n) (a b u v : ZT n) :=
  multiplyData stepF sigmaF (stepData m d a b)
    (sigma m d H (displace (two*m) a u) (displace (two*m) b v))

abbrev relativeF := multiplyF dualF quotientF
def relative (m d H : PTm n) (a b u v : ZT n) :=
  multiplyData dualF quotientF (dual d u v) (shifted m d H a b u v)

variable (m d H : PTm n) (a b u v : ZT n) (hm : Γ ⊢[PRAAx] le one m)
  (hd : Γ ⊢[PRAAx] le (num 5) d) (step : Γ ⊢[PRAAx] le one (size a b))
include hm hd step

theorem shifted_name :
    Γ ⊢[PRAAx] pointCN quotientF (shifted m d H a b u v) :=
  multiply_fast _ _ _ _ (step_name _ _ _ _ hm hd step) (sigma_name _ _ _ _ _ hm hd)

theorem relative_name :
    Γ ⊢[PRAAx] pointCN relativeF (relative m d H a b u v) :=
  multiply_fast _ _ _ _ (dual_name _ _ _ hd) (shifted_name _ _ _ _ _ _ _ hm hd step)

theorem shifted_quotient :
    Γ ⊢[PRAAx] crossEquivalent quotientF (multiplyF multiplierF quotientF)
      (shifted m d H a b u v) (multiplyData multiplierF quotientF
        (multiplier (two*m) d a b u v) (quotient m d H a b)) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have h := sigma_period m d H a b u v hm hd
  dsimp only at h
  ipra_name_ring with [cross_symm _ _ _ _ h,multiplier_name (two*m) d a b u v hN hd,
    step_name m d a b hm hd step,sigma_name m d H a b hm hd]
    using [shifted,quotientF,quotient]

#print axioms shifted_name
#print axioms relative_name
#print axioms shifted_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeQuotient
