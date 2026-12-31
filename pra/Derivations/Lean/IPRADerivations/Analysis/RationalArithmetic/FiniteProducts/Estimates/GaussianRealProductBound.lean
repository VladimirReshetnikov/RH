import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Real upper bounds for Gaussian products

A Gaussian product with real nonnegative factors is bounded by the
rational product of their individual upper bounds. The factors need
not be in normal form. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product subst_product)
open RationalGaussianEmbedding (scalarZero subst_scalarZero scalarOne axis subst_axis
  axis_roundtrip embed_one)
open RationalOrderLaws (positive_nonneg product_nonneg rationalLE_mul_nonneg)
open RationalRepresentationOrder (scalar_one_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v a b : PTm n}

theorem real_mul (u : PTm n) (hv : Γ ⊢[PRAAx] axis v) :
    Γ ⊢[PRAAx] fstT (qmul u v) ≐ multiply (fstT u) (fstT v) :=
  (congrFst ((qmul_recode_right u v).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (axis_roundtrip v hv)))).eqTrans
      (RationalGaussianRealPart.real_product _ _)

def realCap (u a : PTm n) :=
  axis u ⋏ (rationalLE scalarZero (fstT u) ⋏ rationalLE (fstT u) a)

ipra_subst realCap [subst_axis,subst_rationalLE,subst_scalarZero,subst_fstT]

theorem realCap_mul (hu : Γ ⊢[PRAAx] realCap u a) (hv : Γ ⊢[PRAAx] realCap v b) :
    Γ ⊢[PRAAx] realCap (qmul u v) (multiply a b) := by
  have e := real_mul u hv.andE₁
  exact .andI (RationalGaussianEmbedding.axis_multiply _ _ hu.andE₁ hv.andE₁)
    (.andI (rationalLE_congr (.eqRefl _) e.eqSymm (product_nonneg hu.andE₂.andE₁ hv.andE₂.andE₁))
      (rationalLE_congr e.eqSymm (.eqRefl _)
        (rationalLE_mul_nonneg hu.andE₂.andE₁ hv.andE₂.andE₁ hu.andE₂.andE₂ hv.andE₂.andE₂)))

theorem realCap_congr (e : Γ ⊢[PRAAx] u ≐ v) (f : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] realCap v b) : Γ ⊢[PRAAx] realCap u a := by
  ipra_rw [e,f] using [subst_realCap]
  exact h

theorem realCap_product (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      realCap (inst2 A (var 0) (Syn.shift x)) (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] realCap (qprod A N x) (product B N y) := by
  ipra_induct_upto N (by simp [realCap,axis,RationalArgmin.rationalEq,rationalLE,le,Fm.QF])
    using [subst_realCap,subst_qprod,subst_product]
  · ipra_rw [product_zero A x,RationalFiniteProduct.product_zero B y] using [subst_realCap]
    have e : Γ ⊢[PRAAx] fstT (GaussianRationalSyntheticDivision.qone : PTm n) ≐ scalarOne :=
      ((congrFst embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
        (RationalNormalForm.normalize_fixed_point _
          (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
    exact .andI RationalGaussianEmbedding.axis_one
      (.andI (rationalLE_congr (.eqRefl _) e.eqSymm (positive_nonneg scalar_one_positive))
        (rationalLE_congr e.eqSymm (.eqRefl _) (reflexive _)))
  · ipra_step [ih,hi] using [subst_realCap,subst_qprod,subst_product]
    exact realCap_congr (product_succ _ _ _) (RationalFiniteProduct.product_succ _ _ _)
      (realCap_mul ih (h.allOpen.wk.wk.impE hi))

#print axioms real_mul
#print axioms subst_realCap
#print axioms realCap_mul
#print axioms realCap_congr
#print axioms realCap_product

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct
