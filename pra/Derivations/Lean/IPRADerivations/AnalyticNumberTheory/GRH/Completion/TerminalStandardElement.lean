import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGram
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralPowerProduct

/-! Re-export RationalIntegralPowerProduct for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open TerminalLocalCompanion (rows)

export LeanProofs.IPRA.Analysis.RationalIntegralPowerProduct
  (power corrected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original (a : TerminalCorrectedGram.Data n) (p r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (f : Γ ⊢[PRAAx] rows p a.F a.degree) (d : Γ ⊢[PRAAx] rows p a.D a.degree)
    (g : Γ ⊢[PRAAx] rows p a.G a.degree) (z : Γ ⊢[PRAAx] rows p a.Z a.degree) :
    Γ ⊢[PRAAx] integralMatrix p (a.A r) a.degree :=
  corrected p a.F a.D a.G a.Z a.degree (a.auxiliary r) hp hm
    (Foundations.MasterCertificate.sequence_length _ _ _) (TerminalCrossScalar.shaped _ _)
    (TerminalCrossScalar.ready _ _ _ _ _ hm).andE₂.andE₂
    (TerminalCrossScalar.shaped _ _) (TerminalCrossScalar.shaped _ _) f d g z

#print axioms original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardProduct
