import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyLoss

/-! Absorb the denominator of each derivative weight from the extra order of a scalar error. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

theorem divisible_times_weight (p k v x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] le (val p (denominatorOf x)) v)
    (hy : Γ ⊢[PRAAx] sDivisible p (succ k+v) y) :
    Γ ⊢[PRAAx] sDivisible p (succ k) (multiply x y) := by
  let D := productDenominator x y
  let z := multiply x y
  have a := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  have b := Common.pos_of_one_le (denominator_positive (Γ := Γ) y)
  have e : Γ ⊢[PRAAx] val p D ≐ val p (denominatorOf x) :=
    (val_mul hp a b).eqTrans ((congrAdd (.eqRefl _) (val_zero_of_not_dvd hp.andE₁ b hy.andE₁)).eqTrans
      (add_zero _))
  refine positive_order_integral p k z hp (multiply_guard _ _) ?_
  apply lose_denominator p (succ k) v D _ hp (product_denominator_positive _ _)
    (le_congr e.eqSymm (.eqRefl _) hx)
  have pos := pw_pos' (Common.pos_of_two_le hp.andE₁) (succ k+v)
  have hd := dvd_mul' pos (zabs (numeratorOf x)) hy.andE₂
  have h := dvd_congr ((mul_comm _ _).eqTrans (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul _ _).eqSymm) hd
  have cross := zabs_congr (ZT.toZ_eq (RationalArithmetic.multiply_value (Γ := Γ) x y))
  exact dvd_congr ((absolute_scale_right _ _).eqSymm.eqTrans (cross.eqTrans
    ((absolute_scale_right _ _).eqTrans (mul_comm _ _)))) (dvd_mul' pos (denominatorOf z) h)

#print axioms divisible_times_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
