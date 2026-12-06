import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorMonicQuotient

/-! # The exact constant remainder identity of the cyclotomic derivative product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerFactorDerivativeProduct

open_ipra
open GaussianPowerFactorBezout (eulerIdentity)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length cofactor_euler zeroRemainder)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity qmul_add)
open GaussianRationalEulerDerivative (eulerCoefficients euler_evaluation euler_length)
open GaussianRationalHorner (evaluate qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalPolynomialProduct (product product_evaluation)
open GaussianRationalPolynomialProductDerivative (product_derivative)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianCoefficientL1 (subCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

/-- The exact cofactor of the derivative product after subtracting the
constant order is `N H - X H′`. -/
def derivativeProductQuotient (H M N : PTm n) : PTm n :=
  subCoefficients (scaled H (naturalPoint N)) (eulerCoefficients H M) (succ M)

ipra_subst derivativeProductQuotient

theorem derivative_product_quotient_length (H M N : PTm n) :
    Γ ⊢[PRAAx] length (derivativeProductQuotient H M N) ≐ succ M :=
  GaussianRationalMonicCompanion.sub_length _ _ _

theorem derivative_product_quotient_value (H M N z : PTm n) (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (derivativeProductQuotient H M N) z ≐
      qsub (qmul (naturalPoint N) (evaluate H z)) (qmul z (derivative H z)) :=
  (GaussianRationalMonicCompanion.difference_evaluation _ _ (succ M) z
    ((scaled_length _ _).eqTrans hH) (euler_length _ _)).eqTrans
      (qsub_congr (evaluation_linearity _ _ _) (euler_evaluation _ _ _ hH))

private theorem euler_at (B N z : PTm n) (h : Γ ⊢[PRAAx] eulerIdentity B N) :
    Γ ⊢[PRAAx] qmul z (derivative B z) ≐ natScale N (qadd (evaluate B z) qone) := by
  simpa only [eulerIdentity, Fm.subst_eq, GaussianRationalHorner.subst_qmul, GaussianRationalHorner.subst_qadd,
    GaussianRationalHorner.subst_evaluate, GaussianRationalHornerDerivative.subst_evaluate, GaussianRationalSyntheticDivision.subst_qone,
    GaussianRationalNaturalScale.subst_natScale, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h.allE z

private theorem mul_swap (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

private theorem subtract_from_sum (a b c : PTm n) : Γ ⊢[PRAAx]
    qsub (qadd a b) c ≐ qadd (qsub a c) b := by
  unfold qsub
  exact GaussianRationalSumAlgebra.qadd_swap_tail _ _ _

/-- Exact original division identity for the evaluated derivative product.
This uses the stored quotient from monic division, including its padding. -/
theorem derivative_product_evaluation (F m k z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (hZero : Γ ⊢[PRAAx] zeroRemainder F m k) :
    let H := cofactor F m k
    let M := succ (succ k)
    let N := succ k
    Γ ⊢[PRAAx] evaluate (product (eulerCoefficients F m) H m M) z ≐
      qadd (qmul (evaluate F z) (evaluate (derivativeProductQuotient H M N) z)) (naturalPoint N) := by
  let H := cofactor F m k
  let M := succ (succ k)
  let N := succ k
  let Fv := evaluate F z
  let Hv := evaluate H z
  let Df := derivative F z
  let Dh := derivative H z
  let q := naturalPoint N
  let A := qmul (qmul z Df) Hv
  let B := qmul Fv (qmul z Dh)
  let E := product F H m M
  have hH := cofactor_length (Γ := Γ) F m k
  have diff := product_derivative F H m M z hF hH
  have ev := product_evaluation F H m M z hF hH
  have hl := euler_at E N z (cofactor_euler F m k hm hF lead hZero)
  have lhs : Γ ⊢[PRAAx] qmul z (derivative E z) ≐ qadd A B :=
    (qmul_congr (.eqRefl _) diff).eqTrans ((qmul_add _ _ _).eqTrans
      (qadd_congr (qmul_associative z Df Hv).eqSymm (mul_swap z Fv Dh)))
  have rhs : Γ ⊢[PRAAx] natScale N (qadd (evaluate E z) qone) ≐ qadd (qmul Fv (qmul q Hv)) q :=
    (natScale_as_product _ _).eqTrans ((qmul_add _ _ _).eqTrans
      (qadd_congr ((qmul_congr (.eqRefl _) ev).eqTrans (mul_swap q Fv Hv))
        (qmul_one_right q (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)))))
  have total := lhs.eqSymm.eqTrans (hl.eqTrans rhs)
  have solved : Γ ⊢[PRAAx] A ≐ qadd (qmul Fv (qsub (qmul q Hv) (qmul z Dh))) q :=
    (GaussianReciprocalHorner.qsub_add_cancel A B (qmul_canonical _ _)).eqSymm.eqTrans
      ((qsub_congr total (.eqRefl _)).eqTrans
        ((subtract_from_sum _ _ _).eqTrans
          (qadd_congr (GaussianRationalRoundedPower.multiplication_difference _ _ _) (.eqRefl _))))
  exact (product_evaluation _ _ _ _ _ (euler_length F m) hH).eqTrans
    ((qmul_congr (euler_evaluation F m z hF) (.eqRefl _)).eqTrans (solved.eqTrans
      (qadd_congr (qmul_congr (.eqRefl _) (derivative_product_quotient_value H M N z hH).eqSymm) (.eqRefl _))))

end LeanProofs.IPRA.Analysis.GaussianPowerFactorDerivativeProduct
