import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedIntegral

/-! The p-adic value of a nonzero natural scalar in the rational
normalization program. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize subst_integral)
open RationalArithmetic (multiply subst_multiply)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix power subst_power)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalPrimeValuation (nonzero value_multiply value_of_representation subst_nonzero subst_value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationMul (val_one val_congr)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
local notation "ν" => RationalPrimeValuation.value
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_multiple_value (p k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] nonzero (multiply (natCode k) x) ⋏
      ZT.eq (ν p (multiply (natCode k) x)) (ZT.ofNat (val p k) + ν p x) := by
  have h := value_of_representation p (natCode k) one (ZT.ofNat k) hp
    (le_congr (.eqRefl _) (zabs_ofNat k).eqSymm hk) (le_refl _)
    (GaussianRationalSyntheticBounds.natCode_represents k)
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat k)),val p one⟩ : ZT n) (ZT.ofNat (val p k)) :=
    (congrAdd (val_congr p (zabs_ofNat k)) (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  have a := value_multiply p (natCode k) x hp h.andE₁ hx
  refine .andI a.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq h.andE₂,ZT.toZ_eq e]

#print axioms natural_multiple_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
