import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductNonzero
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Core.SumTactics

/-! # Signed logarithm bounds for a product of normalized rational factors

Take products of the input absolute numerators and denominators separately.
They bound the embedded product even after all intermediate reductions,
so the signed logarithm bound transfers to its normalized representation. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.SumTactics (prod_succ')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (qone_bounded bounded_product bound_congr)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_one embed_multiply exact_bound)
open RationalProductValues (regular)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct,
  subst_product → subst_scalarProduct
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {A : ZB} {x z N D : PTm n}

def scalarFactors (f : PTm 2) (A : ZB) (N x D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    under (zabs (numeratorOf (inst2 f (var 0) (Syn.shift x))))
      (denominatorOf (inst2 f (var 0) (Syn.shift x))) (Syn.shift D) (A.val (var 0) (Syn.shift z)))

ipra_subst scalarFactors [Syn.subst_shift,Syn.shift_subst,subst_under,subst_zabs,subst_numeratorOf,
  subst_denominatorOf,subst_inst2,ZB.subst_val]

theorem regular_of_scalarFactors (h : Γ ⊢[PRAAx] scalarFactors f A N x D z) :
    Γ ⊢[PRAAx] regular f N x := by
  unfold regular
  ipra_enter [hi]
  exact (h.allOpen.wk.impE hi).andE₁.andE₁

private def absNum (f : PTm 2) := zabs (numeratorOf f)
private def den (f : PTm 2) := denominatorOf f

private theorem absNum_at (f : PTm 2) (i x : PTm n) :
    inst2 (absNum f) i x = zabs (numeratorOf (inst2 f i x)) := by
  simp only [absNum,inst2,subst_zabs,subst_numeratorOf]

private theorem den_at (f : PTm 2) (i x : PTm n) :
    inst2 (den f) i x = denominatorOf (inst2 f i x) := by
  simp only [den,inst2,subst_denominatorOf]

private theorem bound_scalar_product (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] bounded (embed (scalarProduct f i x))
      (ap2 (prodF (absNum f)) i x) (ap2 (prodF (den f)) i x) := by
  ipra_induct i (le_QF _ _) using [subst_bounded,subst_embed,subst_scalarProduct]
  · exact bound_congr ((embed_congr (product_zero f x)).eqTrans embed_one).eqSymm
      (prod_zero _ _).eqSymm (prod_zero _ _).eqSymm qone_bounded
  · ipra_step [ih] using [subst_bounded,subst_embed,subst_scalarProduct]
    refine bound_congr ((embed_congr (product_succ f _ _)).eqTrans (embed_multiply _ _)).eqSymm
      (prod_succ' _ _ _).eqSymm (prod_succ' _ _ _).eqSymm ?_
    rw [absNum_at,den_at]
    refine bounded_product _ _ _ _ _ _ ?_ (denominator_positive _) ih (exact_bound (denominator_positive _) (represents_self _))
    apply prod_one_le_bounded
    ipra_enter [_hi]
    rw [den_at]
    exact denominator_positive _

theorem under_scalar_product (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] scalarFactors f A N x D z) :
    let q := scalarProduct f N x
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (A.sum N z) := by
  have nz := RationalProductBounds.nonzero_product f N x (regular_of_scalarFactors h)
  have e := bound_scalar_product (Γ := Γ) f N x
  have h' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      under (inst2 (absNum f) (var 0) (Syn.shift x)) (inst2 (den f) (var 0) (Syn.shift x))
        (Syn.shift D) (A.val (var 0) (Syn.shift z))) := by
    rw [absNum_at,den_at]
    exact h
  have r := under_product_sum (absNum f) (den f) A x x z N D hd h'
  exact rational_under (scalarProduct f N x) _ _ D (A.sum N z) nz e r

#print axioms regular_of_scalarFactors
#print axioms under_scalar_product

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
