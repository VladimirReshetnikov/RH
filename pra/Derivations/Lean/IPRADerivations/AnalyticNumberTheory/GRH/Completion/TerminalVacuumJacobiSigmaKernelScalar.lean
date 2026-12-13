import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelLaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit

/-! A unit normalizing factor for the two evaluation columns
of the kernel. It is the square of the explicit inverse at −1/2. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelScalar

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfUnit (reciprocalF reciprocal reciprocal_name half_unit)
open TerminalVacuumJacobiSigmaKernel (kernelF square)
open TerminalVacuumJacobiSigmaNormalize (sigma_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def scaleF := multiplyF reciprocalF reciprocalF
def scale (B d H : PTm n) :=
  multiplyData reciprocalF reciprocalF (reciprocal B d H) (reciprocal B d H)

theorem scale_name (B d H : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN scaleF (scale B d H) :=
  multiply_fast _ _ _ _ (reciprocal_name _ _ _ hB hd) (reciprocal_name _ _ _ hB hd)

theorem scale_unit (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scaleF kernelF) oneF
      (multiplyData scaleF kernelF (scale B d H) (square B d H (halfPoint B) o)) z := by
  ipra_name_ring with [sigma_name B d H (halfPoint B) o hB hd,reciprocal_name B d H hB hd,
    half_unit B d H z hB hd] using [scaleF,scale,kernelF,square]

#print axioms scale_name
#print axioms scale_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelScalar
