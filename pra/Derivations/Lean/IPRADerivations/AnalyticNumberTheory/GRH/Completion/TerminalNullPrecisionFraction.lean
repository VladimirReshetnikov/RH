import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Integral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential

/-! Losing the valuation of a common denominator suffices for
congruence of the normalized fractions. The cancellation removes a
single copy of the denominator even when it is divisible by p. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
export LeanProofs.IPRA.Analysis.GradedExponential
  (gradedList subst_gradedList graded_list_at gradedFactors gradedShifts gradeOutput
   subst_gradedFactors subst_gradedShifts subst_gradeOutput graded_product graded_product_shift
   exponentialGrade exponentialWhole exponentialOrder subst_exponentialGrade
   subst_exponentialWhole subst_exponentialOrder graded_surplus graded_exponential_cover
   graded_numerator gradedExponentialTerm subst_gradedExponentialTerm expansionTerm
   subst_expansionTerm graded_exponential_integral)

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (graded_fraction_integral)

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (represents)
open RationalPrimeCongruence (congruent absoluteCrossDifference)
open RationalNormalForm (absolute_scale_right)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open ValuationMul (val_mul)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem precision_cancel (p k d z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] dvd (pw p (k + val p d)) (z*d)) :
    Γ ⊢[PRAAx] dvd (pw p k) z := by
  ipra_cases (zero_or_succ z) as [empty,pos] with [hp,hd,h]
  · exact dvd_of_eq' (pw_pos' (Common.pos_of_two_le hp.andE₁) k) (w := zero)
      (empty.eqTrans (mul_zero _).eqSymm)
  · have product := Common.one_le_mul _ _ (Common.one_le_of_pos pos) hd
    have bound := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le product) h
    have sum := le_congr (.eqRefl _) (val_mul hp pos (Common.pos_of_one_le hd)) bound
    exact dvd_of_le_val hp.andE₁ (by ipra_le sl sum)

theorem fraction_cross_same_denominator (x y d : PTm n) (a b : ZT n)
    (hx : Γ ⊢[PRAAx] represents x a d) (hy : Γ ⊢[PRAAx] represents y b d) :
    Γ ⊢[PRAAx] absoluteCrossDifference x y * d ≐
      zabs (a-b) * (denominatorOf x * denominatorOf y) := by
  let u := numeratorOf x * ZT.ofNat (denominatorOf y) - numeratorOf y * ZT.ofNat (denominatorOf x)
  refine (absolute_scale_right u d).eqSymm.eqTrans ?_
  refine .eqTrans ?_ (absolute_scale_right (a-b) (denominatorOf x * denominatorOf y))
  apply zabs_congr
  have e := ZT.toZ_eq hx
  have f := ZT.toZ_eq hy
  simp only [u,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul] at e f ⊢
  linear_combination -(Groth.ι (Q.mk Γ (denominatorOf y))) * e +
    (Groth.ι (Q.mk Γ (denominatorOf x))) * f

theorem precision_fraction (p k d : PTm n) (a b : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] dvd (pw p (k + val p d)) (zabs (a-b))) :
    Γ ⊢[PRAAx] congruent (pw p k) (normalize a d) (normalize b d) := by
  refine precision_cancel p k d _ hp hd ?_
  have eq := fraction_cross_same_denominator _ _ d a b
    (normalize_preserves_value a d hd) (normalize_preserves_value b d hd)
  exact dvd_congr eq.eqSymm (dvd_mul' (pw_pos' (Common.pos_of_two_le hp.andE₁) _) _ h)

theorem precision_remainder (M x y : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] dvd M (zabs (ZT.ofNat x - ZT.ofNat y)) := by
  have pos := Common.pos_of_one_le hM
  let q := ZT.ofNat (quo x M) - ZT.ofNat (quo y M)
  refine dvd_of_eq' pos (w := zabs q) ?_
  refine .eqTrans ?_ (zabs_scale M q)
  apply zabs_congr
  simp only [q,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  rw [natEq (div_mod_at (x := x) pos).andE₁, natEq (div_mod_at (x := y) pos).andE₁]
  simp only [Q.mk_add,Q.mk_mul,map_add,map_mul,natEq h]
  ring

theorem precision_natural_fraction (p k d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rem x (pw p (k + val p d)) ≐ rem y (pw p (k + val p d))) :
    Γ ⊢[PRAAx] congruent (pw p k) (normalize (ZT.ofNat x) d) (normalize (ZT.ofNat y) d) :=
  precision_fraction _ _ _ _ _ hp hd
    (precision_remainder _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) h)

#print axioms precision_cancel
#print axioms fraction_cross_same_denominator
#print axioms precision_fraction
#print axioms precision_remainder
#print axioms precision_natural_fraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
