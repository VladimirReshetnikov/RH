import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianNaturalAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Embed the natural and signed readings of a local matrix coefficient into the Gaussian congruence calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalIntegralCoefficientCertificate (integerScalar)
open SpreadCodedPAdicIntegrality (qIntegral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (visible_remainder q_agree_natural_qmul q_agree_natural_mul)

theorem visible_integral (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (visibleNat x) :=
  RationalPrimeDivisibility.q_integral_natural p x hp

theorem visible_basis (p k Z i N j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (basisWeights (pw p k) Z i N) j))
      (integerScalar (cell Z i j)) :=
  q_agree_congr (visible_congr (basis_weight_at _ _ _ _ _ hj).eqSymm) (.eqRefl _)
    (q_agree_embed hp (basis_agreement _ _ _ hp))

#print axioms visible_integral
#print axioms visible_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
