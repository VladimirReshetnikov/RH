import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedValuation

/-! Divisibility inside the prime-local rationals, including zero.
The denominator need not be a unit before division. -/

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
open TerminalIndexedCharge (weight subst_weight)
open TerminalIndexedValuation (scaled pays)
open RationalAlgebra (multiply_associative multiply_congr)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
variable {n : ℕ} {Γ : List (Fm PTm n)}

def clears (p c y : PTm n) := integral p (multiply (TerminalIndexedCharge.weight p zero one c) y)
ipra_subst clears [TerminalIndexedCharge.subst_weight]

theorem clears_iff (p c y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (clears p c y)
      (nonzero y ⟶ le (c + val p (denominatorOf y)) (val p (zabs (numeratorOf y)))) := by
  have h := scaled p y zero one c hp
  refine .andI ?_ ?_
  · ipra_enter [ok,hy] with [h]
    have s := (h.iffMpr ok).impE hy
    change _ ⊢[PRAAx] le (zero + (val p (denominatorOf y) + (c*one + zero*zero)))
      (val p (zabs (numeratorOf y)) + (c*zero + zero*one) + zero) at s
    ipra_le sl s
  · ipra_enter [ok] with [h]
    apply h.iffMp
    unfold pays
    ipra_enter [hy] with [ok]
    have s := ok.impE hy
    change _ ⊢[PRAAx] le (zero + (val p (denominatorOf y) + (c*one + zero*zero)))
      (val p (zabs (numeratorOf y)) + (c*zero + zero*one) + zero)
    ipra_le sl s

theorem clears_product (p c x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] clears p c x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] clears p c (multiply x y) :=
  integral_congr _ (multiply_associative _ _ _).eqSymm (integral_multiply _ _ _ hp hx hy)

theorem clears_sum (f : PTm 2) (p c N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      clears (Syn.shift p) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] clears p c (RationalFiniteSum.sum f N x) := by
  refine integral_congr _ (RationalSumLinearity.sum_homogeneous _ _ _ _).eqSymm
    (RationalDeterminantPrimeIntegral.integral_sum _ _ _ _ hp ?_)
  unfold RationalDeterminantPrimeIntegral.integralTerms
  ipra_enter [hi] using [subst_pairT,TerminalIndexedCharge.subst_weight]
  exact integral_congr _ (RationalSumLinearity.scaled_term _ _ _ _) (h.allOpen.wk.impE hi)

#print axioms clears_iff
#print axioms clears_product
#print axioms clears_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
