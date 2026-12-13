import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyEstimate

/-! Multiplication by a rational can consume at most the valuation of its denominator. At positive order a normalized numerator divisible by the prime has unit denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
open Valuation (val)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)
open ValuationMul (val_mul not_dvd_one val_zero_of_not_dvd)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (pos_mul')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' gcd_greatest' dvd_trans')
open LeanProofs.IPRA.Foundations.GapDecision (zabs_mul)
open RationalNormalForm (wellFormed)
open RationalArithmetic (productDenominator product_denominator_positive multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lose_denominator (p k v D X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] le (val p D) v)
    (h : Γ ⊢[PRAAx] dvd (pw p (k+v)) (D*X)) :
    Γ ⊢[PRAAx] dvd (pw p k) X := by
  ipra_cases (zero_or_succ X) as [z,hx] with [hp,hd,hv,h]
  · exact dvd_congr z.eqSymm (rem_zero _)
  · have d := Common.pos_of_one_le hd
    have a := le_val_of_dvd hp.andE₁ (pos_mul' d hx) h
    have b := le_congr (.eqRefl _) (val_mul hp d hx) a
    exact dvd_of_le_val hp.andE₁ (by ipra_le sl b + sl hv)

theorem positive_order_integral (p k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] sDivisible p (succ k) x := by
  have pos := Common.pos_of_two_le hp.andE₁
  have h1 := WeightedMangoldt.pw_dvd_pw hp.andE₁ (Common.one_le_succ k)
  have h2 := dvd_trans' pos (pw_pos' pos _) (dvd_congr_left (pw_one _) h1) h
  refine .andI (.impI ?_) h
  have g := gcd_greatest' (b := denominatorOf x) pos.wk h2.wk Prf.hyp0
  exact .botE _ (.impE (not_dvd_one hp.andE₁.wk) (dvd_congr hw.andE₂.andE₂.wk g))

#print axioms lose_denominator
#print axioms positive_order_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
