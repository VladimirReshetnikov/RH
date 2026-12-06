import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalDerivativeBuffers
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalLinearDerivative
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct

/-! # Product rule for the original finite polynomial multiplication program -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProductDerivative

open_ipra
open GaussianRationalDerivativeBuffers (derivative_ext zeros_derivative append_derivative pad_derivative added_derivative)
open GaussianRationalHorner (horner hornerF horner_zero horner_succ evaluate qadd qmul qzero)
open GaussianRationalHornerDerivative (derivativePrefix prefixF prefix_zero prefix_succ)
open GaussianRationalPolynomialBuffers (zeros zeros_length appendZero leftPad added added_length distribute_right)
open GaussianRationalPolynomialProduct (stage product stage_length stage_zero_entries stage_step_buffers stage_evaluation)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalSumAlgebra (qadd_associative shuffle_four)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qzero_canonical qmul_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

private theorem stage_zero_derivative (P Q M z : PTm n) : Γ ⊢[PRAAx] derivative (stage P Q M zero) z ≐ qzero :=
  (derivative_ext _ (zeros M) z M ((stage_length _ _ _ _).eqTrans (add_zero M))
    (zeros_length M) (stage_zero_entries P Q M)).eqTrans (zeros_derivative M z)

theorem stage_step_derivative (P Q M t z : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ M) : Γ ⊢[PRAAx]
    derivative (stage P Q M (succ t)) z ≐ qadd (qadd (qmul (derivative (stage P Q M t) z) z)
      (evaluate (stage P Q M t) z)) (qmul (entry P t) (derivative Q z)) := by
  let A := appendZero (stage P Q M t)
  let B := leftPad (scaled Q (entry P t)) t
  let L := M+succ t
  have rows := stage_step_buffers P Q M t hQ
  have compare := derivative_ext (stage P Q M (succ t)) (added A B L) z L
    (stage_length _ _ _ _) (added_length A B L) rows.andE₂.andE₂
  exact compare.eqTrans ((added_derivative A B L z rows.andE₁ rows.andE₂.andE₁).eqTrans
    (qadd_congr (append_derivative _ _)
      ((pad_derivative _ _ _).eqTrans (GaussianRationalLinearDerivative.scaled_derivative Q (entry P t) z))))

private theorem multiply_swap (a b z : PTm n) : Γ ⊢[PRAAx]
    qmul (qmul a b) z ≐ qmul (qmul a z) b :=
  (GaussianReciprocalHorner.qmul_associative a b z).eqTrans
    ((qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative b z)).eqTrans
      (GaussianReciprocalHorner.qmul_associative a z b).eqSymm)

private def derivativeLaw (P Q M z t : PTm n) : Fm PTm n :=
  derivative (stage P Q M t) z ≐ qadd (qmul (derivativePrefix P z t) (evaluate Q z))
    (qmul (horner P z t) (derivative Q z))
ipra_subst derivativeLaw

private theorem derivative_step (P Q M z t : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ M)
    (ih : Γ ⊢[PRAAx] derivativeLaw P Q M z t) : Γ ⊢[PRAAx] derivativeLaw P Q M z (succ t) := by
  let d := derivativePrefix P z t
  let v := horner P z t
  let w := evaluate Q z
  let e := derivative Q z
  let a := entry P t
  refine (stage_step_derivative P Q M t z hQ).eqTrans ?_
  have first : Γ ⊢[PRAAx] qmul (derivative (stage P Q M t) z) z ≐
      qadd (qmul (qmul d z) w) (qmul (qmul v z) e) :=
    (qmul_congr ih (.eqRefl _)).eqTrans ((distribute_right _ _ _).eqTrans
      (qadd_congr (multiply_swap d w z) (multiply_swap v e z)))
  have grouped : Γ ⊢[PRAAx] qadd (qadd (qadd (qmul (qmul d z) w) (qmul (qmul v z) e)) (qmul v w)) (qmul a e)
      ≐ qadd (qmul (qadd (qmul d z) v) w) (qmul (qadd (qmul v z) a) e) :=
    (shuffle_four _ _ _ _).eqTrans (qadd_congr (distribute_right _ _ _).eqSymm (distribute_right _ _ _).eqSymm)
  exact (qadd_congr (qadd_congr first (stage_evaluation P Q M z t hQ)) (.eqRefl _)).eqTrans
    (grouped.eqTrans (qadd_congr (qmul_congr (prefix_succ P z t).eqSymm (.eqRefl _))
      (qmul_congr (horner_succ P z t).eqSymm (.eqRefl _))))

private theorem stage_derivative (P Q M z t : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ M) :
    Γ ⊢[PRAAx] derivativeLaw P Q M z t := by
  let sh := fun x : PTm n => Syn.shift x
  have hs : Γ.map Fm.shift ⊢[PRAAx] length (sh Q) ≐ succ (sh M) := by
    simpa only [sh, Fm.shift, Fm.subst_eq, Foundations.SequenceComposition.subst_length, PTm.subst_succ, Syn.shift] using hQ.shift
  have all : Γ ⊢[PRAAx] .all (derivativeLaw (sh P) (sh Q) (sh M) (sh z) (var 0)) := by
    ipra_qfind [sh, subst_derivativeLaw]
    · exact (stage_zero_derivative P Q M z).eqTrans
        (((qadd_congr ((qmul_congr (prefix_zero P z) (.eqRefl _)).eqTrans (qmul_zero_left _))
          ((qmul_congr (horner_zero P z) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans (qzero_add _ qzero_canonical)).eqSymm)
    · exact derivative_step _ _ _ _ _ hs.wk Prf.hyp0
  ipra_simpa_inst [sh, subst_derivativeLaw] using all.allE t

/-- The exact derivative of the generated convolution is the product rule
on the two original coefficient buffers, at their original runtime degrees. -/
theorem product_derivative (P Q N M z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ M) :
    Γ ⊢[PRAAx] derivative (product P Q N M) z ≐ qadd (qmul (derivative P z) (evaluate Q z))
      (qmul (evaluate P z) (derivative Q z)) :=
  (stage_derivative P Q M z (succ N) hQ).eqTrans
    (qadd_congr (qmul_congr (congrAp3 prefixF hP.eqSymm (.eqRefl _) (.eqRefl _)) (.eqRefl _))
      (qmul_congr (congrAp3 hornerF hP.eqSymm (.eqRefl _) (.eqRefl _)) (.eqRefl _)))

end LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProductDerivative
