import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfTwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodFactor

/-! The normalized sigma value at −1/2 has an explicit inverse
on every 2B grid. This point is uniformly available as a second
evaluation point for degree-two theta products. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfUnit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiSigmaHalfScalar (restoreF restore restore_name restore_unit)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint twisted_one)
open TerminalVacuumJacobiSigmaName (candidateF candidateData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def reciprocalF := multiplyF restoreF tF
def reciprocal (B d H : PTm n) :=
  multiplyData restoreF tF (restore d H) (factorData (two*B) d (halfPoint B) o)

theorem reciprocal_name (B d H : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN reciprocalF (reciprocal B d H) :=
  multiply_fast _ _ _ _ (restore_name d H hd) (factor_name _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd)

theorem half_unit (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sigmaF reciprocalF) oneF
      (multiplyData sigmaF reciprocalF (sigma B d H (halfPoint B) o) (reciprocal B d H)) z := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  ipra_name_ring with [scalar_name d H hd,restore_name d H hd,restore_unit d H z hd,twisted_one B d z hB hd,
    factor_name _ d (halfPoint B) o hN hd,inverse_name _ d (halfPoint B) o hN hd,inverse_pair _ d (halfPoint B) o hN hd]
    using [sigmaF,sigma,candidateF,candidateData,reciprocalF,reciprocal]

#print axioms reciprocal_name
#print axioms half_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfUnit
