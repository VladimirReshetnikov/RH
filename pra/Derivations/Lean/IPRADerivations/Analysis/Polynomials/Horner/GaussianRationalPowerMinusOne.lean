import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalDerivativeBuffers

/-! # Finite coefficients and logarithmic derivative of X^m - 1 -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPowerMinusOne

open_ipra
open GaussianRationalHorner (horner hornerF horner_canonical evaluate qzero qadd qmul qmul_canonical)
open GaussianRationalHornerDerivative (evaluate_constant)
open GaussianRationalEulerDerivative (eulerCoefficients euler_evaluation euler_length euler_coefficient)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity)
open GaussianRationalNaturalScale
  (natScale naturalPoint natScale_as_product natScale_congr natScale_zero natScale_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qmul_zero_right qone_canonical)
open GaussianRationalLinearProduct (horner_ext)
open GaussianCoefficientL1 (subCoefficients)
open GaussianRationalMonicCompanion (sub_length)
open GaussianRationalDerivativeBuffers (pad_derivative)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

def coefficientBody : PTm 2 := RationalArithmetic.select (Signum.sg (var 0)) qone qzero
def monomial (m : PTm n) : PTm n := sequence coefficientBody (succ m) zero
def paddedOne (m : PTm n) : PTm n := leftPad (singleton qone) m
def polynomial (m : PTm n) : PTm n := subCoefficients (monomial m) (paddedOne m) (succ m)

ipra_subst monomial
ipra_subst paddedOne
ipra_subst polynomial

theorem monomial_length (m : PTm n) : Γ ⊢[PRAAx] length (monomial m) ≐ succ m := sequence_length _ _ _
theorem padded_one_length (m : PTm n) : Γ ⊢[PRAAx] length (paddedOne m) ≐ succ m :=
  (pad_length _ _).eqTrans ((congrAdd (.eqRefl m) (singleton_length qone)).eqTrans (by ipra_ring))

theorem polynomial_length (m : PTm n) : Γ ⊢[PRAAx] length (polynomial m) ≐ succ m := sub_length _ _ _

theorem coefficient_at (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (monomial m) i ≐ RationalArithmetic.select (Signum.sg i) qone qzero := by
  simpa only [monomial, coefficientBody, inst2, RationalArithmetic.subst_select, Signum.sg,
    GaussianRationalSyntheticDivision.subst_qone, GaussianRationalHorner.subst_qzero,
    PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero]
    using sequence_decode coefficientBody (x := (zero : PTm n)) hi

private theorem scaled_monomial_coefficients (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (eulerCoefficients (monomial m) m) i ≐
      entry (scaled (monomial m) (naturalPoint m)) i := by
  let C := monomial m
  let a := entry C i
  have source := euler_coefficient C m i hi
  have target := (scaled_lookup C (naturalPoint m) i (lt_congr (.eqRefl _) (monomial_length m).eqSymm hi)).eqTrans
    (natScale_as_product m a).eqSymm
  refine source.eqTrans (Prf.orE (lt_or_le zero i) ?_ ?_) |>.eqTrans target.eqSymm
  · have hz := (coefficient_at m i hi.wk).eqTrans
      (RationalArithmetic.select_one _ _ _ ((Common.congrSg (Common.pos_of_one_le' i Prf.hyp0)).eqTrans (Signum.sg_succ _)))
    have vanish (k : PTm n) : (lt zero i :: Γ) ⊢[PRAAx] natScale k a ≐ qzero :=
      (natScale_congr (.eqRefl _) hz).eqTrans ((natScale_as_product _ _).eqTrans (qmul_zero_right _))
    exact (vanish (monus m i)).eqTrans (vanish m).eqSymm
  · have hz : (le i zero :: Γ) ⊢[PRAAx] i ≐ zero := le_antisymm Prf.hyp0 (zero_le i)
    exact natScale_congr ((congrMonus (.eqRefl _) hz).eqTrans (monus_zero m)) (.eqRefl _)

theorem monomial_euler (m z : PTm n) :
    Γ ⊢[PRAAx] qmul z (derivative (monomial m) z) ≐ natScale m (evaluate (monomial m) z) := by
  let C := monomial m
  let A := eulerCoefficients C m
  let B := scaled C (naturalPoint m)
  have h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ m)) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0)) := by
    refine .allI (.impI ?_)
    simpa only [A, B, C, Syn.shift, subst_entry, PTm.subst_succ, subst_monomial,
      GaussianRationalEulerDerivative.subst_eulerCoefficients, GaussianRationalNaturalScale.subst_naturalPoint,
      GaussianRationalCoefficientScaling.subst_scaled] using
      scaled_monomial_coefficients (Syn.shift m) (var 0) Prf.hyp0
  have compare : Γ ⊢[PRAAx] evaluate A z ≐ evaluate B z :=
    (congrAp3 hornerF (euler_length C m) (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_ext A B z (succ m) (succ m) h (le_refl _)).eqTrans
        (congrAp3 hornerF ((scaled_length C (naturalPoint m)).eqTrans (monomial_length m)).eqSymm (.eqRefl _) (.eqRefl _)))
  exact (euler_evaluation C m z (monomial_length m)).eqSymm.eqTrans
    (compare.eqTrans ((evaluation_linearity C (naturalPoint m) z).eqTrans (natScale_as_product _ _).eqSymm))

theorem polynomial_evaluation (m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial m) z ≐ qsub (evaluate (monomial m) z) qone :=
  (GaussianRationalMonicCompanion.difference_evaluation (monomial m) (paddedOne m) (succ m) z
    (monomial_length m) (padded_one_length m)).eqTrans
      (qsub_congr (.eqRefl _) ((pad_evaluation _ _ _).eqTrans
        ((singleton_evaluation qone z).eqTrans (GaussianTranslatedNonconstant.recode_eq qone qone_canonical))))

/-- The literal binomial supplies the Euler differential identity
`z*(X^m-1)'(z) = m*((X^m-1)(z)+1)`. -/
theorem polynomial_euler (m z : PTm n) : Γ ⊢[PRAAx]
    qmul z (derivative (polynomial m) z) ≐ natScale m (qadd (evaluate (polynomial m) z) qone) := by
  let C := monomial m
  let V := evaluate C z
  have derivativeOne : Γ ⊢[PRAAx] derivative (paddedOne m) z ≐ qzero :=
    (pad_derivative _ _ _).eqTrans (evaluate_constant _ _ (singleton_length qone))
  have d := GaussianRationalHornerDerivative.difference_evaluation (Γ := Γ) C (paddedOne m) (succ m) z
    (monomial_length m) (padded_one_length m)
  have normalized : Γ ⊢[PRAAx] qadd (evaluate (polynomial m) z) qone ≐ V :=
    (GaussianRationalSyntheticDivision.qadd_congr (polynomial_evaluation m z) (.eqRefl _)).eqTrans
      ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
        (GaussianRationalLinearProduct.add_sub_right qone V (horner_canonical _ _ _)))
  exact (qmul_congr (.eqRefl _) (d.eqTrans (qsub_congr (.eqRefl _) derivativeOne))).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference _ _ _).eqSymm.eqTrans
      ((qsub_congr (monomial_euler m z) (qmul_zero_right z)).eqTrans
        ((GaussianRationalReconstruction.qsub_zero_right _ (natScale_canonical m V)).eqTrans
          (natScale_congr (.eqRefl _) normalized.eqSymm))))

end LeanProofs.IPRA.Analysis.GaussianRationalPowerMinusOne
