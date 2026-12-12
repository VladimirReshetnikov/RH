import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRatio
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.EvalTactics

/-! An automatic finite digit budget for a rational matrix. Summing
the actual denominator valuations suffices, without factoring any
number-field discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open FactorVector (subst_val)
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalFiniteSum (canonical_equal)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed denominator_positive)
open RationalPrimeValuation (ratio)
open RationalRepresentations (represents_multiply represents_self)
open RationalSupMetric (denominatorOf numeratorOf)
open TerminalLocalCoefficient (transfer)
open Valuation (val cof_eq cof_not_dvd cof_eq_succ_pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clear (p x v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] le (val p (denominatorOf x)) v) :
    Γ ⊢[PRAAx] integral p (multiply (ratio p v zero) x) := by
  let D := denominatorOf x
  let u := val p D
  let t := pw p (monus v u)
  let c := quo D (pw p u)
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive x
  have pos := Common.pos_of_one_le hd
  have hc : Γ ⊢[PRAAx] le one c := Common.one_le_of_pos (cof_eq_succ_pred hp.andE₁ pos)
  have unit := cof_not_dvd hp.andE₁ pos
  have ho := pw_one_le (le_trans (le_succ_self one) hp.andE₁) zero
  have eq : Γ ⊢[PRAAx] pw p v ≐ pw p u*t :=
    (congrAp2 powF (eq_add_of_le hv) (.eqRefl p)).eqTrans (pw_add p u (monus v u))
  have prod := represents_multiply (ratio p v zero) x (ZT.ofNat (pw p v)) (numeratorOf x)
    _ D (normalize_preserves_value _ _ ho) (represents_self x)
  refine transfer _ ?_ (integral_normalize p c (ZT.ofNat t*numeratorOf x) hp hc unit)
  apply canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ hc) prod
    (normalize_preserves_value _ _ hc) (Common.one_le_mul _ _ ho hd) hc
  apply ZT.derive
  have den : Γ ⊢[PRAAx] D ≐ pw p u*c := cof_eq hp.andE₁
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,natEq (pw_zero (Γ := Γ) p)]
  rw [natEq eq,natEq den]
  ipra_simps
  ring

def rowBody : PTm 2 :=
  val (fstT (var 1)) (denominatorOf (entry (sndT (var 1)) (var 0)))
def row (p X m : PTm n) := ap2 (sumF rowBody) m (pairT p X)
def body : PTm 2 :=
  row (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))
def digits (p A m : PTm n) := ap2 (sumF body) m (pairT p (pairT A m))
ipra_subst row
ipra_subst digits

private theorem row_read (p X j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody j (pairT p X) ≐ val p (denominatorOf (entry X j)) := by
  ipra_eval [rowBody,subst_val]

private theorem read (p A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT p (pairT A m)) ≐ row p (entry A i) m := by
  ipra_eval [body]

theorem enough (p A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (val p (denominatorOf (cell A i j))) (digits p A m) := by
  have a := le_congr (row_read p (entry A i) j) (.eqRefl _) (term_le_sum rowBody hj)
  have b := le_congr (read p A m i) (.eqRefl _) (term_le_sum body hi)
  exact le_trans a b

#print axioms clear
#print axioms enough

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedDenominator
