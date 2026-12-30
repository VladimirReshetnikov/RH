import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Finite products of polynomials of different degrees

Use one convolution per factor with the running sum of the degree
bounds. The output also covers an empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialProductFold

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 := constant qone one
private def step (f d : PTm 2) : PTm 3 :=
  product (var 1) (inst2 f (var 0) (var 2)) (ap2 (sumF d) (var 0) (var 2)) (inst2 d (var 0) (var 2))

def fold (f d : PTm 2) (N x : PTm n) := ap2 (rec2 start (step f d)) N x
ipra_subst fold

theorem fold_zero (f d : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] fold f d zero x ≐ constant qone one := by
  simpa [start,fold] using rec2_zero (Γ := Γ) start (step f d) x

theorem fold_succ (f d : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] fold f d (succ N) x ≐
      product (fold f d N x) (inst2 f N x) (ap2 (sumF d) N x) (inst2 d N x) := by
  simpa [step,fold] using rec2_succ (Γ := Γ) start (step f d) N x

theorem fold_length (f d : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] length (fold f d N x) ≐ succ (ap2 (sumF d) N x) := by
  ipra_cases zero_or_succ N as [hz,hs]
  · exact (congrFst ((congrAp2 _ hz (.eqRefl _)).eqTrans (fold_zero f d x))).eqTrans
      ((constant_length _ _ (le_refl one)).eqTrans
        (congrSucc ((congrAp2 (sumF d) hz (.eqRefl x)).eqTrans (sum_zero d x))).eqSymm)
  · exact (congrFst ((congrAp2 _ hs (.eqRefl _)).eqTrans (fold_succ f d _ x))).eqTrans
      ((product_length _ _ _ _).eqTrans
        (congrSucc ((congrAp2 (sumF d) hs (.eqRefl x)).eqTrans (sum_succ' d _ x))).eqSymm)

def matchesAt (f d g : PTm 2) (N x z y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    length (inst2 f (var 0) (Syn.shift x)) ≐ succ (inst2 d (var 0) (Syn.shift x)) ⋏
    evaluate (inst2 f (var 0) (Syn.shift x)) (Syn.shift z) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst matchesAt [Syn.shift_subst,Syn.subst_shift]

theorem fold_evaluation (f d g : PTm 2) (N x z y : PTm n)
    (h : Γ ⊢[PRAAx] matchesAt f d g N x z y) :
    Γ ⊢[PRAAx] evaluate (fold f d N x) z ≐ qprod g N y := by
  ipra_induct_upto N
  · exact (evaluate_congr (fold_zero f d x) (.eqRefl _)).eqTrans
      ((constant_evaluation _ _ _).eqTrans ((recode_eq _ qone_canonical).eqTrans
        (GaussianRationalFiniteProduct.product_zero g y).eqSymm))
  · ipra_step [ih,_hi]
    ipra_scope i sh Δ
    have read : Δ ⊢[PRAAx]
        length (inst2 f i (sh x)) ≐ succ (inst2 d i (sh x)) ⋏
        evaluate (inst2 f i (sh x)) (sh z) ≐ inst2 g i (sh y) := h.atBoundedStep
    exact (evaluate_congr (fold_succ f d i (sh x)) (.eqRefl _)).eqTrans
      ((product_evaluation _ _ _ _ _ (fold_length _ _ _ _) read.andE₁).eqTrans
        ((qmul_congr ih read.andE₂).eqTrans (GaussianRationalFiniteProduct.product_succ _ _ _).eqSymm))

#print axioms fold_zero
#print axioms fold_succ
#print axioms fold_length
#print axioms fold_evaluation

end LeanProofs.IPRA.Analysis.GaussianPolynomialProductFold
