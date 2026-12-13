import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedClear

/-! Spend the p factor from the source power on either a nonunit
coordinate or an excess grade. The coefficient itself need not be a unit. -/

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
open private value_zero_of_abs from IPRADerivations.Analysis.RationalArithmetic.Distances.Scalar.RationalSupMetric
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_code (y : PTm n) (hf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y)
    (hne : Γ ⊢[PRAAx] neg (y ≐ RationalGaussianEmbedding.scalarZero)) :
    Γ ⊢[PRAAx] nonzero y := by
  ipra_cases (zero_or_succ (zabs (numeratorOf y))) as [hz,hs] with [hf,hne]
  · refine .botE _ (hne.impE ?_)
    refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ hf
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalRepresentations.represents_self y)
      (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
      (RationalNormalForm.denominator_positive y) (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul,value_zero_of_abs _ hz,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  exact Order.zero_lt_of_eq_succ hs

def oneBudget (p V D I g z : PTm n) :=
  le one z ⋏ le (val p z) one ⋏ le (g + V*D*val p z) (V*I + V*D)

theorem budget_of_clears (p V D I g z y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y)
    (hne : Γ ⊢[PRAAx] neg (y ≐ RationalGaussianEmbedding.scalarZero))
    (h : Γ ⊢[PRAAx] clears p one y) (b : Γ ⊢[PRAAx] oneBudget p V D I g z) :
    Γ ⊢[PRAAx] weightedBudget p V D I g z y := by
  have d := ((clears_iff _ _ _ hp).iffMp h).impE (nonzero_code y hf hne)
  have s := le_trans (le_add_right one _) d
  refine .andI b.andE₁ (.andI (le_trans b.andE₂.andE₁ s) (le_trans b.andE₂.andE₂ ?_))
  exact add_le_add_left _ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ s))

#print axioms nonzero_code
#print axioms budget_of_clears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
