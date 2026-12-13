import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetPrices

/-! The valuation test can be proved on any representative at the required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalPrimeValuation (subst_nonzero subst_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply multiply_guard)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Valuation (val)
local notation "ν" => RationalPrimeValuation.value
open RationalNormalForm (denominator_positive)
open RationalArithmetic (add negative)
open RationalRepresentations (represents_add represents_self)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_add sDivisible_congr
  sDivisible_mono sDivisible_multiply sDivisible_zero_exp sDivisible_normalize sDivisible_congr_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)

variable {Γ : List (Fm PTm 1)}

theorem restore_difference (x y : PTm 1) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add (add x (negative y)) y ≐ x := by
  have d := denominator_positive (Γ := Γ) x
  have e := denominator_positive (Γ := Γ) y
  have h := represents_add _ _ _ _ _ _ (represents_self (Γ := Γ) x)
    (RationalArithmetic.negative_value y)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _) hx
    (represents_add _ _ _ _ _ _ h (represents_self y)) (represents_self x)
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ d e) e) d ?_
  ipra_lc

theorem price_of_residue (p k x y : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] wellFormed x) (h : Γ ⊢[PRAAx] agreesAt p k x y)
    (hy : Γ ⊢[PRAAx] sDivisible p k y) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat k) (ν p x) := by
  have z := sDivisible_congr p k (restore_difference x y hx) (sDivisible_add hp h hy)
  have den := denominator_valuation_zero p x hp z.andE₁
  ipra_enter [nz] with [hp,z,den]
  have bound := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le nz) z.andE₂
  exact le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm
    (add_zero _).eqSymm bound

#print axioms restore_difference
#print axioms price_of_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
