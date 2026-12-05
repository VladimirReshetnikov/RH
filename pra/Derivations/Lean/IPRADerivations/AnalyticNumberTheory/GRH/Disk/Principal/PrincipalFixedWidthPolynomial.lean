import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedPrimePowerBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedRealBand
import IPRADerivations.Foundations.NumeralPrimes

/-! Literal arithmetic for the principal height-zero inverse width.
The exact expression is a quartic polynomial with two nonzero terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFixedWidthPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalAllModuliRealBand (marginDenominator widthDenominator)
open GaussianCoefficientNameBounds (unit)
open PrincipalRightUniformDerivative (valueCap derivativeCap outerNumerator)
open PrincipalTaylorUniformCoefficientBound (sourceCoefficientCap)
open PrincipalTaylorQuarterCoefficientBound (commonCoefficientCap)
open PrincipalTaylorCommonCutoff (cutoffCostAt)
open NonprincipalOuterTaylorAbelRows (dropFactor)
open NonprincipalOuterGainDyadicRate (blockWidth)
open QuarticTaylorCoefficientProgram (anchor)
variable {n : ℕ} {Γ : List (Fm PTm n)}
private def A : ℕ := 147456
private def R : ℕ := 8*A-2
def quartic : ℕ := 16*(2*A)*(4*18*A+4)*R^2*(R+1)
def cubic : ℕ := 16*(1+(36*A^2+6*A+5)*R^2*(R+1))

/-- The inverse width in the fixed report is exactly αq⁴+βq³. -/
theorem width_exact (q : PTm n) :
    Γ ⊢[PRAAx] widthDenominator q zero ≐ q*q*q*(num quartic*q+num cubic) := by
  have za : Γ ⊢[PRAAx] anchor zero ≐ num A :=
    (congrMul (pw_numeral 2 10) ((congrAp2 powF (.eqRefl two) (zero_add (num 12))).eqTrans (pw_numeral 12 2))).eqTrans
      (Foundations.NumeralPrimes.num_mul (2^10) (12^2))
  have ra : Γ ⊢[PRAAx] outerNumerator zero ≐ num R := congrSucc (Common.monus_of_eq
    ((congrMul (.eqRefl (num 8)) za).eqTrans (by change Γ ⊢[PRAAx] num 8*num 147456 ≐ num 3+num 1179645; ipra_ring)))
  have aa : Γ ⊢[PRAAx] monus (anchor zero) one ≐ num (A-1) := Common.monus_of_eq
    (za.eqTrans (by change Γ ⊢[PRAAx] num 147456 ≐ one+num 147455; ipra_ring))
  have ww : Γ ⊢[PRAAx] blockWidth 3 ≐ num 9 := by
    change Γ ⊢[PRAAx] succ (two*succ (num 3)) ≐ num 9
    ipra_ring
  have a := natEq za
  have m := natEq aa
  have r := natEq ra
  have w := natEq ww
  have d := natEq (show Γ ⊢[PRAAx] dropFactor 3 ≐ (num 18 : PTm n) from .eqRefl _)
  apply deriveNat
  dsimp only [widthDenominator,marginDenominator,valueCap,derivativeCap,sourceCoefficientCap,commonCoefficientCap,cutoffCostAt]
  ipra_simps
  rw [a,m,r,w,d]
  norm_num [A,R,quartic,cubic]
  ring

/-- A single dyadic upper bound for the actual inverse width works at
every positive modulus, independently of either report height. -/
theorem dyadic (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (widthDenominator q zero) (unit (num 107)*(q*q*q*q)) := by
  have total : Γ ⊢[PRAAx] num quartic+num cubic ≐ num (quartic+cubic) := by
    apply deriveNat
    ipra_simps
    exact (Nat.cast_add quartic cubic).symm
  have hl := le_congr total.eqSymm (pw_numeral 2 107).eqSymm
    (Foundations.NumeralPrimes.num_le (Γ := Γ) (show quartic+cubic ≤ 2^107 by decide))
  have oneMore : Γ ⊢[PRAAx] le (num cubic) (num cubic*q) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num cubic) hq)
  have a : Γ ⊢[PRAAx] le (num quartic*q+num cubic) (unit (num 107)*q) :=
    le_trans (add_le_add_left (num quartic*q) oneMore)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right q hl))
  exact le_congr (width_exact q).eqSymm (by ipra_ring) (mul_le_mul_left (q*q*q) a)

/-- A dyadic condition using only q and the physical ordinate implies
the actual lower bound for the prescribed principal Taylor value. -/
theorem stored (q J L a b u v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (band : Γ ⊢[PRAAx] le (unit (num 107)*(q*q*q*q)*PrincipalPoleOrdinateFloor.height u v) b) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (GaussianRationalHorner.evaluate (PrincipalTaylorSplit.source q J
        (succ (CountedDiskPrincipalSplitChart.reportSplitStage q J L))) (RetainedLocalEvaluatorAgreement.centeredQuery J a b u v b))
      (num 3) (two*marginDenominator q) :=
  CountedDiskPrincipalFixedRealBand.stored q J L a b u v hq hL hb half right
    (le_trans (mul_le_mul_right _ (dyadic q hq)) band)

/-- The sharper prime-power band has an affine inverse width, with
exactly the coefficients of the corresponding all-moduli polynomial. -/
theorem prime_power_width_exact (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q ≐ num 4*(num quartic*q+num cubic) := by
  have hc := Common.one_le_mul _ _ (Common.one_le_mul _ _ hq hq) hq
  apply Common.mul_cancel_eq (Common.pos_of_one_le hc)
  have same : Γ ⊢[PRAAx] (q*q*q)*CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q ≐
      num 4*widthDenominator q zero := by
    unfold CountedDiskPrincipalFixedPrimePowerBand.widthDenominator widthDenominator marginDenominator
    ipra_ring
  exact same.eqTrans ((congrMul (.eqRefl _) (width_exact q)).eqTrans (by ipra_ring))

/-- Each prime power has a band of half-width at least 1/(2^109 q),
independent of report height and the exponent in its prime-power form. -/
theorem prime_power_dyadic (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q) (unit (num 109)*q) := by
  have hc := Common.one_le_mul _ _ (Common.one_le_mul _ _ hq hq) hq
  have scale : Γ ⊢[PRAAx] num 4*unit (num 107) ≐ unit (num 109) :=
    (mul_comm _ _).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 2).eqSymm).eqTrans
     ((pw_add two (num 107) (num 2)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))))
  apply Common.mul_cancel_le hc
  apply le_congr _ _ (mul_le_mul_left (num 4) (dyadic q hq))
  · unfold CountedDiskPrincipalFixedPrimePowerBand.widthDenominator widthDenominator marginDenominator
    ipra_ring
  · refine (by ipra_ring : Γ ⊢[PRAAx] num 4*(unit (num 107)*(q*q*q*q)) ≐ (q*q*q)*((num 4*unit (num 107))*q)).eqTrans ?_
    exact congrMul (.eqRefl _) (congrMul scale (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFixedWidthPolynomial
