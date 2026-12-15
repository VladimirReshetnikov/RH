import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedExponential

/-! The actual scalar term at the selected root component has
prime-integral denominator after normalization. The exponent of p
in its input uses the combined grade before extracting any factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize)
open RationalIntegerNormalization (normalize subst_normalize normalize_integer normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (value_of_representation val_prime_power)
open TerminalJetExponential (scales divisor subst_divisor divisor_positive divisor_value)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul val_congr not_dvd_one)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_normalized (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] integral p (normalize (ZT.ofNat zero) d) := by
  have z (D : PTm n) := normalize_integer (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero) D
  have eq (D : PTm n) : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero) (ZT.ofNat D*ZT.ofNat zero) := by
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    ipra_simps
    ring
  refine integral_congr p ((z d hd (eq d)).eqTrans (z one (le_refl _) (eq one)).eqSymm) ?_
  exact integral_normalize p one _ hp (le_refl _) (not_dvd_one hp.andE₁)

theorem graded_fraction_integral (p d k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (paid : Γ ⊢[PRAAx] le (val p d) k) :
    Γ ⊢[PRAAx] integral p (normalize (ZT.ofNat (pw p k * x)) d) := by
  ipra_cases (zero_or_succ x) as [empty,pos] with [hp,hd,paid]
  · ipra_rw [empty,mul_zero] using [subst_integral,subst_normalize,ZT.subst_ofNat]
    exact zero_normalized _ _ hp hd
  · have u := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have a := le_congr (.eqRefl _) (zabs_ofNat _).eqSymm
      (Common.one_le_mul _ _ u (Common.one_le_of_pos pos))
    have v := value_of_representation p _ d _ hp a hd (normalize_preserves_value _ d hd)
    have num := (val_congr p (zabs_ofNat _)).eqTrans
      ((val_mul hp (Common.pos_of_one_le u) pos).eqTrans (congrAdd (val_prime_power _ _ hp) (.eqRefl _)))
    apply RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp (normalize_well_formed _ _ hd)
    refine .impI (Prf.wk ?_)
    refine PolynomialBisection.zle_congr rfl (ZT.toZ_eq v.andE₂).symm ?_
    exact le_congr (zero_add _).eqSymm (num.eqSymm.eqTrans (add_zero _).eqSymm)
      (le_trans paid (le_add_right _ _))

def gradedExponentialTerm (p W D A Z m : PTm n) :=
  normalize (ZT.ofNat (pw p (exponentialWhole p W D A m) * gradeInput Z m)) (divisor p m)
ipra_subst gradedExponentialTerm [subst_normalize,ZT.subst_ofNat,subst_divisor]

theorem graded_exponential_integral (p W D I C A Z m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] gradedList p W D I A Z m) :
    Γ ⊢[PRAAx] integral p (gradedExponentialTerm p W D A Z m) := by
  unfold gradedExponentialTerm
  ipra_rw [graded_numerator p W D I A Z m h] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact graded_fraction_integral _ _ _ _ hp (divisor_positive p m hp)
    (le_congr (divisor_value p m hp).eqSymm (.eqRefl _)
      (graded_exponential_cover p W D I C A m hp hW scale hI))

#print axioms graded_fraction_integral
#print axioms graded_exponential_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
