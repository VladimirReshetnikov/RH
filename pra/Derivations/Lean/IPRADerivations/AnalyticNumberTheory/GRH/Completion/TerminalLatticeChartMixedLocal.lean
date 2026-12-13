import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTable

/-! The reduced denominator of a p-integral rational detected
at a known spacing divides the p-free part. Scaling by just this
cofactor gives an integer, preserving all p-adic information. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegerNormalization (normalize_preserves_value normalize_integer)
open RationalRepresentations (represents_multiply represents_self)

theorem cofactor_dvd (p R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hd : Γ ⊢[PRAAx] dvd (denominatorOf x) R) :
    Γ ⊢[PRAAx] dvd (denominatorOf x) (cofactor p R) := by
  have h := positive_form (denominator_positive (Γ := Γ) x)
  have g := DiophantineNumberTheory.Coprime.gcd_comm_one h (LeanProofs.IPRA.gcd_prime hp hx)
  exact DiophantineNumberTheory.Coprime.gauss h (Totient.coprime_pow h g (Valuation.val p R))
    (dvd_congr (Valuation.cof_eq hp.andE₁) hd)

theorem scaled_denominator (J x : PTm n) (h : Γ ⊢[PRAAx] dvd (denominatorOf x) J) :
    Γ ⊢[PRAAx] denominatorOf (multiply (normalize (ZT.ofNat J) one) x) ≐ one := by
  let d := denominatorOf x
  let a := ZT.ofNat (quo J d) * numeratorOf x
  have e := eq_of_dvd' (positive_form (denominator_positive x)) h
  have r := represents_multiply (Γ := Γ) (normalize (ZT.ofNat J) one) x _ _ one d
    (normalize_preserves_value _ _ (le_refl one)) (represents_self x)
  have z := RationalFiniteSum.canonical_equal _ (normalize a one) _ _ _ _
    (RationalArithmetic.multiply_guard _ _) (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    r (normalize_preserves_value _ _ (le_refl one))
    (Common.one_le_mul _ _ (le_refl one) (denominator_positive x)) (le_refl one)
    (by ipra_lc [a,d] ZT.toZ Γ (numeratorOf x) * natEq e)
  exact (congrSucc (congrSnd z)).eqTrans (RationalIntegerNormalization.normalize_unit_denominator _)

def charged (c x j : PTm n) := multiply (RationalScalarPowerGaussianEmbedding.power c j) x

ipra_subst charged [RationalScalarPowerGaussianEmbedding.subst_power]

theorem charged_integer (p R c x j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p (charged c x j))
    (hd : Γ ⊢[PRAAx] dvd (denominatorOf (charged c x j)) R) :
    Γ ⊢[PRAAx] denominatorOf (multiply (weightAt (cofactor p R) c j) x) ≐ one := by
  refine Prf.eqTrans ?_ (scaled_denominator _ _ (cofactor_dvd _ _ _ hp hx hd))
  exact congrSucc (congrSnd (RationalAlgebra.multiply_associative _ _ _))

#print axioms charged_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
