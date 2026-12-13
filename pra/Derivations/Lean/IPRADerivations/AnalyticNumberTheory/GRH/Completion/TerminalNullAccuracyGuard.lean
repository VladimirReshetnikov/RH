import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyMultiply
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Core.SumLemmas

/-! The sum of denominator valuations gives a single internal precision bound for every entry of the functional. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

theorem weight_agreement (p k v a b w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] le (val p (denominatorOf w)) v)
    (h : Γ ⊢[PRAAx] agreesAt p (succ k+v) a b) :
    Γ ⊢[PRAAx] agreesAt p (succ k) (multiply a w) (multiply w b) := by
  refine sDivisible_congr _ _ ?_ (divisible_times_weight _ _ _ _ _ hp hw h)
  exact (multiply_add _ _ _).eqTrans
    (add_congr (multiply_commutative _ _) (multiply_negative _ _))

def denominatorOrders (p : PTm 1) (F : PTm 2) : PTm 2 :=
  val (inst1 p (var 1)) (denominatorOf F)

def guardDigits (p : PTm 1) (F : PTm 2) (J : PTm 1) :=
  ap2 (sumF (denominatorOrders p F)) J (var 0 : PTm 1)

theorem guard_covers {Δ : List (Fm PTm 1)} (p : PTm 1) (F : PTm 2) (J j : PTm 1)
    (hj : Δ ⊢[PRAAx] lt j J) :
    Δ ⊢[PRAAx] le (val p (denominatorOf (inst2 F j (var 0)))) (guardDigits p F J) := by
  have h := term_le_sum (denominatorOrders p F) (x := var 0) hj
  rw [denominatorOrders,inst2,FactorVector.subst_val,subst_inst1,Syn.subst_var,
    RationalSupMetric.subst_denominatorOf] at h
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_inst] at h
  exact h

#print axioms weight_agreement
#print axioms guard_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
