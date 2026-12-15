import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalSignedPower

/-! # Natural representatives of signed powers at arbitrary precision -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open FiniteExponential (normalized_power_zero normalized_power_succ)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral_normalize)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open private pair_agrees from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedResidue (p k z : PTm n) :=
  scalarResidue p k (normalize (LogarithmExponentialCoefficients.value z) one)
ipra_subst signedResidue [subst_scalarResidue,subst_normalize,LogarithmExponentialCoefficients.subst_value]

theorem signed_power_agreement (p k h r j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (v : Γ ⊢[PRAAx] agreesAt p k (normalize (LogarithmExponentialCoefficients.value h) one) (natCode r)) :
    Γ ⊢[PRAAx] agreesAt p k (normalize (FiniteExponential.power h j) one) (natCode (pw r j)) := by
  ipra_induct j using [subst_agreesAt,subst_normalize,FiniteExponential.subst_power,subst_natCode,pw]
  · exact agree_congr (normalized_power_zero h).eqSymm (GaussianRationalSyntheticBounds.natCode_congr
      (pw_zero r).eqSymm) (natural_agreement hp (.eqRefl _))
  · ipra_step [ih] with [hp,v] using [subst_prime,subst_agreesAt,subst_normalize,FiniteExponential.subst_power,
      subst_natCode,pw,LogarithmExponentialCoefficients.subst_value]
    ipra_scope i sh Δ shifting [h,r]
    have u := integral_normalize _ one (FiniteExponential.power h' i) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
    exact agree_congr (normalized_power_succ h' i).eqSymm
      (GaussianRationalSyntheticBounds.natCode_congr (pw_succ r' i).eqSymm)
      (pair_agrees _ _ _ _ _ _ hp u ih v)

#print axioms signed_power_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
