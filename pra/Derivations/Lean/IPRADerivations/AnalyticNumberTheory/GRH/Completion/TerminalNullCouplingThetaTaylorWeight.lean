import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticScaling

/-! # Reduce one signed Taylor term times a quadratic exponential term

The weights on the two signed numerators are p^i/i! and p^j/j!.
The second term had degree 2j and denominator p^j j! before
the substitution Z ↦ p Z. Both weights already occur in the
cleared curve calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral integral_normalize integral_multiply)
open RationalQuadraticExponential (summand scale_summand)
open LogarithmExponentialCoefficients (value subst_value)
open FiniteExponential (power subst_power)
open private clear_ratio from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRatio

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedWeight (p k i z : PTm n) :=
  weight p k (i+i) i * scalarResidue p k (normalize (LogarithmExponentialCoefficients.value z) one)
ipra_subst signedWeight [subst_weight,subst_scalarResidue,subst_normalize,LogarithmExponentialCoefficients.subst_value]

def taylorWeight (p k d A h j : PTm n) :=
  let i := monus d (j+j)
  signedWeight p k i (entry A i) * signedWeight p k j (FiniteExponential.powerCode h j)
ipra_subst taylorWeight [subst_signedWeight,subst_entry,FiniteExponential.subst_powerCode]

private theorem pair_agrees (p k a b r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a)
    (u : Γ ⊢[PRAAx] agreesAt p k a (natCode r))
    (v : Γ ⊢[PRAAx] agreesAt p k b (natCode s)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply a b) (natCode (r*s)) :=
  agree_chain hp (agree_integral_factor hp ha v) (VectorJet.multiply_natural s hp u)

private theorem signed_weight (p k i z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let y := multiply (expRatio p (i+i) i) (normalize (LogarithmExponentialCoefficients.value z) one)
    Γ ⊢[PRAAx] integral p y ⋏ agreesAt p k y (natCode (signedWeight p k i z)) := by
  have a := exp_ratio_integral p (i+i) i hp (le_refl _)
  have b := integral_normalize p one (LogarithmExponentialCoefficients.value z) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
  exact .andI (integral_multiply _ _ _ hp a b)
    (pair_agrees _ _ _ _ _ _ hp a (scalar_residue p k _ hp a) (scalar_residue p k _ hp b))

theorem taylor_weight (p k d A h j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (pw p d)) (summand p d A h j))
      (natCode (taylorWeight p k d A h j)) := by
  let i := monus d (j+j)
  have e := scale_summand p d A h j _ _ hp hj (exp_ratio_factorial p i hp) (clear_ratio p (j+j) j hp)
  have a := signed_weight p k i (entry A i) hp
  have b := signed_weight p k j (FiniteExponential.powerCode h j) hp
  exact agree_congr e.eqSymm (.eqRefl _) (pair_agrees _ _ _ _ _ _ hp a.andE₁ a.andE₂ b.andE₂)

#print axioms taylor_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
