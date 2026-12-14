import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Prime integrality of scaled rational sums

For a reduced rational code a lower bound of zero on the signed
valuation suffices to make its denominator prime to p. The test only
needs to hold for nonzero entries of the scaled sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeIntegralSum

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_greatest')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd not_dvd_one)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral integralTerms integral_sum)
open RationalNormalForm (wellFormed denominator_positive)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSumLinearity (sum_homogeneous scaled_term)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A non-reduced denominator can carry a canceled factor of p, so the
well-formedness of x matters here. -/
theorem integral_of_nonnegative (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat zero) (value p x)) :
    Γ ⊢[PRAAx] integral p x := by
  let A := zabs (numeratorOf x)
  let D := denominatorOf x
  have hd := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  change Γ ⊢[PRAAx] neg (dvd p D)
  ipra_enter [bad] with [hp,hx,h,hd]
  have u : dvd p D :: Γ ⊢[PRAAx] neg (dvd p A) := .impI
    ((not_dvd_one hp.andE₁).wk.impE (dvd_congr hx.andE₂.andE₂.wk
      (gcd_greatest' (prime_eq_succ_pred hp.wk) Prf.hyp0 bad.wk)))
  ipra_cases (zero_or_succ A) as [hz,hs] with [hp,h,hd,bad,u]
  · exact u.impE (dvd_congr hz.eqSymm (rem_zero p))
  have ua := val_zero_of_not_dvd hp.andE₁ hs u
  have vd := Common.one_le_of_pos (val_eq_succ_pred_of_dvd hp.andE₁ hd bad)
  have paid := h.impE (Common.one_le_of_pos hs)
  have bound := le_congr (zero_add (val p D)) ((add_zero (val p A)).eqTrans ua) paid
  exact le_lt_absurd _ bound vd

theorem integral_of_scaled_terms (f : PTm 2) (p c N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (multiply (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] integral p (multiply c (RationalFiniteSum.sum f N x)) := by
  ipra_rw [(sum_homogeneous f N c x).eqSymm] using [subst_integral]
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hi]
  have h := terms.allOpen.wk.impE hi
  ipra_rw [scaled_term] using [subst_integral]
  exact h

theorem scaled_sum_integral (f : PTm 2) (p h N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (multiply (Syn.shift (natCode (pw p h))) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p h)) (RationalFiniteSum.sum f N x)) :=
  integral_of_scaled_terms f p _ N x hp terms

/-- Normalized multiplication supplies the reduced codes for the local
tests. Neither the common scalar nor the raw summands must be reduced. -/
theorem integral_of_scaled_values (f : PTm 2) (p c N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      let t := multiply (Syn.shift c) (inst2 f (var 0) (Syn.shift x))
      nonzero t ⟶ zle (ZT.ofNat zero) (value (Syn.shift p) t))) :
    Γ ⊢[PRAAx] integral p (multiply c (RationalFiniteSum.sum f N x)) := by
  refine integral_of_scaled_terms _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp] using [subst_multiply,subst_inst2]
  exact integral_of_nonnegative _ _ hp (multiply_guard _ _) (terms.allOpen.wk.impE hi)

#print axioms integral_of_nonnegative
#print axioms integral_of_scaled_terms
#print axioms scaled_sum_integral
#print axioms integral_of_scaled_values

end LeanProofs.IPRA.Analysis.RationalPrimeIntegralSum
