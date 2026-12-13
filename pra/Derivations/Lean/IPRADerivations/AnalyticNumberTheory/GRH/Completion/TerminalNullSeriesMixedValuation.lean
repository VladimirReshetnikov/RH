import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNatural

/-! Clear the common scalar code in the Euler identity and
retain the denominator of the unmarked power coefficient. -/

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

theorem euler_valuation (p k K x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hK : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] integral p y)
    (h : Γ ⊢[PRAAx] multiply (natCode k) x ≐ multiply (natCode K) y) :
    Γ ⊢[PRAAx] le (val p K + val p (denominatorOf x)) (val p k + val p (zabs (numeratorOf x))) := by
  have l := natural_multiple_value p k x hp hk hx
  ipra_rw [h] at l using [subst_nonzero,subst_value]
  have ny := (TerminalIndexedFactors.factors _ _ l.andE₁).andE₂
  have r := natural_multiple_value p K y hp hK ny
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (val p k) + ν p x) (ZT.ofNat (val p K) + ν p y) :=
    ZT.derive ((ZT.toZ_eq l.andE₂).symm.trans (ZT.toZ_eq r.andE₂))
  have d := denominator_valuation_zero p y hp hy
  change Γ ⊢[PRAAx] val p k + val p (zabs (numeratorOf x)) + (zero + val p (denominatorOf y)) ≐
    val p K + val p (zabs (numeratorOf y)) + (zero + val p (denominatorOf x)) at eq
  ipra_rw [d,zero_add,add_zero,zero_add] at eq
  exact le_congr (.eqRefl _) eq.eqSymm (add_le_add_right _ (le_add_right _ _))

#print axioms euler_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
