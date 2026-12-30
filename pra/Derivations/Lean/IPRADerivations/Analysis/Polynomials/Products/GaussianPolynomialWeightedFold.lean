import IPRADerivations.Analysis.Polynomials.Products.GaussianPolynomialProductFold
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-! # A common monomial factor in a product of polynomials

If each input value is a power times a polynomial, the powers add
and the remaining factors can be multiplied at their reduced widths.
No division or nonzero hypotheses are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialProductFold

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMonicReduction (constant_evaluation)
open GaussianRationalPolynomialProduct (product_evaluation)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalReciprocal (power powerF power_zero)
open GaussianRationalPowerAlgebra (power_add qmul_shuffle)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedAt (f d e g : PTm 2) (N x z y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    length (inst2 f (var 0) (Syn.shift x)) ≐ succ (inst2 d (var 0) (Syn.shift x)) ⋏
    inst2 g (var 0) (Syn.shift y) ≐
      qmul (power (Syn.shift z) (inst2 e (var 0) (Syn.shift x)))
        (evaluate (inst2 f (var 0) (Syn.shift x)) (Syn.shift z)))

ipra_subst weightedAt [Syn.shift_subst,Syn.subst_shift]

theorem fold_weighted (f d e g : PTm 2) (N x z y : PTm n)
    (h : Γ ⊢[PRAAx] weightedAt f d e g N x z y) :
    Γ ⊢[PRAAx] qprod g N y ≐ qmul (power z (ap2 (sumF e) N x)) (evaluate (fold f d N x) z) := by
  ipra_induct_upto N
  · refine (product_zero g y).eqTrans (Prf.eqSymm ?_)
    have unit := ((evaluate_congr (fold_zero (Γ := Γ) f d x) (.eqRefl z)).eqTrans
      (constant_evaluation _ _ _)).eqTrans (recode_eq _ qone_canonical)
    exact (qmul_congr ((congrAp2 powerF (sum_zero e x) (.eqRefl _)).eqTrans (power_zero z))
      unit).eqTrans (qmul_one_right _ qone_canonical)
  · ipra_step [ih,_hi]
    ipra_scope i sh Δ
    have read : Δ ⊢[PRAAx]
        length (inst2 f i (sh x)) ≐ succ (inst2 d i (sh x)) ⋏
        inst2 g i (sh y) ≐ qmul (power (sh z) (inst2 e i (sh x)))
          (evaluate (inst2 f i (sh x)) (sh z)) := h.atBoundedStep
    refine (product_succ g i (sh y)).eqTrans ((qmul_congr ih read.andE₂).eqTrans
      ((qmul_shuffle _ _ _ _).eqTrans ?_))
    exact qmul_congr ((congrAp2 powerF (sum_succ' e i (sh x)) (.eqRefl (sh z))).eqTrans
      (power_add _ _ _)).eqSymm
      ((evaluate_congr (fold_succ f d i (sh x)) (.eqRefl (sh z))).eqTrans
        (product_evaluation _ _ _ _ _ (fold_length _ _ _ _) read.andE₁)).eqSymm

#print axioms fold_weighted

end LeanProofs.IPRA.Analysis.GaussianPolynomialProductFold
