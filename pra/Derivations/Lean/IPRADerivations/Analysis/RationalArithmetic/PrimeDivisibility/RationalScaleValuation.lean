import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.Core.InductTactics

/-! Read valuation inequalities from divisibility after a rational change of scale. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalScaleValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open Valuation (val pw_pos')
open ValuationMul (val_one val_mul val_congr)
open ValuationAdd (val_mono)
open FactorVector (subst_val)
open Fermat (subst_prime)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem val_power (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] val p (pw x k) ≐ k * val p x := by
  ipra_induct k (by trivial) using [subst_val]
  · exact (val_congr _ (pw_zero _)).eqTrans ((val_one hp.andE₁).eqTrans (zero_mul _).eqSymm)
  · ipra_step [ih] with [hp,hx] using [subst_prime,subst_val]
    have pos := Common.pos_of_one_le hx
    exact (val_congr _ (pw_succ _ _)).eqTrans
      ((val_mul hp (pw_pos' pos _) pos).eqTrans ((congrAdd ih (.eqRefl _)).eqTrans (by ipra_ring)))

def clears (T S x k : PTm n) :=
  dvd (denominatorOf x * pw S k) (zabs (numeratorOf x) * pw T k)

ipra_subst clears [dvd]

theorem compare (p T S x k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero x) (h : Γ ⊢[PRAAx] clears T S x k) :
    Γ ⊢[PRAAx] le (val p (denominatorOf x) + k*val p S)
      (val p (zabs (numeratorOf x)) + k*val p T) := by
  have hd := denominator_positive (Γ := Γ) x
  have a := Common.pos_of_one_le (Common.one_le_mul _ _ hd (pw_one_le hs k))
  have b := Common.pos_of_one_le (Common.one_le_mul _ _ hx (pw_one_le ht k))
  refine le_congr ?_ ?_ (val_mono hp.andE₁ a b h)
  · exact (val_mul hp (Common.pos_of_one_le hd) (pw_pos' (Common.pos_of_one_le hs) k)).eqTrans
      (congrAdd (.eqRefl _) (val_power _ _ _ hp hs))
  · exact (val_mul hp (Common.pos_of_one_le hx) (pw_pos' (Common.pos_of_one_le ht) k)).eqTrans
      (congrAdd (.eqRefl _) (val_power _ _ _ hp ht))

#print axioms val_power
#print axioms compare

end LeanProofs.IPRA.Analysis.RationalScaleValuation
