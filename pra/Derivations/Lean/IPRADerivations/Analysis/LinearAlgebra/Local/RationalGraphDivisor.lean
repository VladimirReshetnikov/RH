import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphIndex
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-! # A single integer measuring the local costs of a rational map

The top block of the saturated graph basis clears W at every prime.
The absolute value of its determinant is positive and has exactly the
optimal clearing costs as its prime valuations. It therefore divides
any positive integer satisfying all the local cost bounds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open RationalLocalClearing (clearCost)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisor (W L r : PTm n) := zabs (numeratorOf (determinant (S W L r) r))

ipra_subst divisor [subst_zabs,subst_numeratorOf,subst_determinant,subst_S]

theorem divisor_pos (W L r : PTm n) : Γ ⊢[PRAAx] le one (divisor W L r) := by
  ipra_rcases spec (Γ := Γ) W L r as ⟨_,_,_,_,_,nz⟩
  exact nz

theorem divisor_val (W L r : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (divisor W L r) ≐ clearCost p W L r := by
  have den := determinant_denominator_one _ _ (spec (Γ := Γ) W L r).andE₁
  have zeroVal := (val_congr p den).eqTrans (val_one hp.andE₁)
  exact (add_zero _).eqSymm.eqTrans ((index W L r hp).eqTrans
    ((congrAdd (.eqRefl _) zeroVal).eqTrans (add_zero _)))

theorem divisor_dvd (W L r N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      le (clearCost (var 0) (Syn.shift W) (Syn.shift L) (Syn.shift r)) (val (var 0) (Syn.shift N)))) :
    Γ ⊢[PRAAx] dvd (divisor W L r) N := by
  apply dvd_of_all_val_le (Common.pos_of_one_le (divisor_pos W L r)) (Common.pos_of_one_le hN)
  ipra_enter [bit] using [subst_val,subst_divisor]
  have hp := prime_of_isP bit
  exact le_congr (divisor_val _ _ _ hp).eqSymm (.eqRefl _) (h.allOpen.wk.impE hp)

#print axioms divisor_pos
#print axioms divisor_val
#print axioms divisor_dvd

end LeanProofs.IPRA.Analysis.RationalGraphColumns
