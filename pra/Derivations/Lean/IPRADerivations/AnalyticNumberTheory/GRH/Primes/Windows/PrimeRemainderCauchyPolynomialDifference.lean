import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientL1

/-! Subtracting original finite polynomial coefficient buffers gives
the exact difference of their original Horner evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyPolynomialDifference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianCoefficientL1 (subCoefficients sub_lookup subF zip_length subst_subCoefficients)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem difference_length (C E d : PTm n) :
    Γ ⊢[PRAAx] length (subCoefficients C E (succ d)) ≐ succ d := zip_length subF C E (succ d)

theorem difference_coefficient (C E d j : PTm n) :
    Γ ⊢[PRAAx] coefficient (subCoefficients C E (succ d)) d j ≐ qsub (coefficient C d j) (coefficient E d j) :=
  sub_lookup C E (succ d) (monus d j) (Order.lt_succ_of_le (Common.monus_le_self d j))

/-- Coefficient subtraction gives the exact original Horner difference. -/
theorem difference_evaluation (C E d z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hE : Γ ⊢[PRAAx] length E ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (subCoefficients C E (succ d)) z ≐ qsub (evaluate C z) (evaluate E z) := by
  let U := subCoefficients C E (succ d)
  let P := GaussianRationalPowerExpansion.data C d z
  let Q := GaussianRationalPowerExpansion.data E d z
  have left := evaluate_power_sum (Γ := Γ) U d z (difference_length C E d)
  have right := qsub_congr (evaluate_power_sum C d z hC) (evaluate_power_sum E d z hE)
  refine left.eqTrans (?_ : Γ ⊢[PRAAx] powerSum U d z ≐ qsub (evaluate C z) (evaluate E z))
  refine (GaussianRationalFiniteSum.sum_congr_bounded termBody (differenceBody termBody termBody) (succ d)
    (GaussianRationalPowerExpansion.data U d z) (pairT P Q) (.allI (.impI ?_))).eqTrans
      ((finite_sum_difference termBody termBody (succ d) P Q).eqTrans right.eqSymm)
  let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
  let D := Syn.shift d
  let Z := Syn.shift z
  let A := Syn.shift C
  let B := Syn.shift E
  let i : PTm (n+1) := var 0
  let w := power Z i
  have a := term_body_at (Γ := Δ) (subCoefficients A B (succ D)) D Z i
  have b := term_body_at (Γ := Δ) A D Z i
  have c := term_body_at (Γ := Δ) B D Z i
  have rhs := (difference_body_at (Γ := Δ) termBody termBody i (GaussianRationalPowerExpansion.data A D Z)
    (GaussianRationalPowerExpansion.data B D Z)).eqTrans (qsub_congr b c)
  have e := (qmul_congr (difference_coefficient (Γ := Δ) A B D i) (.eqRefl w)).eqTrans
    ((qmul_commutative _ w).eqTrans ((multiplication_difference w _ _).eqSymm.eqTrans
      (qsub_congr (qmul_commutative w _) (qmul_commutative w _))))
  simpa only [Δ,D,Z,A,B,i,U,P,Q,Syn.shift,PTm.subst_succ,subst_subCoefficients,subst_pairT,GaussianRationalPowerExpansion.subst_data]
    using a.eqTrans (e.eqTrans rhs.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyPolynomialDifference
