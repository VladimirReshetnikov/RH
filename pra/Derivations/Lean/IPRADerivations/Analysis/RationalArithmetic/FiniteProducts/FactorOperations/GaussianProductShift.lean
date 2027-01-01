import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianPairedProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Chain
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.IntervalBranch

/-! # Shifting a finite Gaussian product

The two lists have the same length. Insert ones at the front and
require that the entries displaced beyond the end were already one.
Splitting an extended list at both cuts also handles shifts longer
than the list. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalProductAlgebra (product_one_of_terms constant_one_product)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def extend (g : PTm 2) : PTm 2 :=
  below (var 0) (fstT (var 1)) (inst2 g (var 0) (sndT (var 1))) qone

private theorem extend_at (g : PTm 2) (i d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (extend g) i (pairT d y) ≐ below i d (inst2 g i y) qone := by
  ipra_eval [extend,subst_below,subst_inst2,subst_qone]
  change Γ ⊢[PRAAx] below i d (inst2 g i (sndT (pairT d y))) qone ≐ _
  ipra_rw [snd_pair] using [subst_below,subst_inst2]

private theorem extend_product (g : PTm 2) (d y b : PTm n) :
    Γ ⊢[PRAAx] qprod (extend g) (d+b) (pairT d y) ≐ qprod g d y := by
  refine ipra_chain [product_split (extend g) d b (pairT d y), qmul_congr ?_ ?_,
    qmul_one_right _ (product_canonical g d y)]
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    exact (extend_at _ _ _ _).eqTrans (of_lt _ _ hi)
  · refine product_one_of_terms _ _ _ ?_
    ipra_enter [_hi]
    exact ipra_chain [offset_at _ _ _ _,extend_at _ _ _ _,of_le _ _ (le_add_right _ _)]

theorem shifted_product (f g : PTm 2) (d b x y : PTm n)
    (front : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      below (var 0) (Syn.shift d) (inst2 g (var 0) (Syn.shift y)) qone ≐ qone))
    (copy : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      below (var 0 + Syn.shift b) (Syn.shift d)
        (inst2 g (var 0 + Syn.shift b) (Syn.shift y)) qone ≐ inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] qprod g d y ≐ qprod f d x := by
  refine ipra_chain [← extend_product g d y b,product_index_congr _ (add_comm d b) (.eqRefl _),
    product_split (extend g) b d (pairT d y),qmul_commutative _ _,qmul_congr ?_ ?_,
    qmul_one_right _ (product_canonical f d x)]
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    refine ipra_chain [offset_at _ _ _ _,congrInst2 _ (add_comm _ _) (.eqRefl _),
      extend_at _ _ _ _,?_]
    exact copy.allOpen.wk.impE hi
  · refine product_one_of_terms _ _ _ ?_
    ipra_enter [hi]
    exact (extend_at _ _ _ _).eqTrans (front.allOpen.wk.impE hi)

theorem product_decompose (f g h : PTm 2) (d x y z : PTm n)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      qmul (inst2 f (var 0) (Syn.shift x)) qone ≐
      qmul (inst2 g (var 0) (Syn.shift y)) (inst2 h (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] qprod f d x ≐ qmul (qprod g d y) (qprod h d z) := by
  refine ipra_chain [← qmul_one_right _ (product_canonical f d x),
    qmul_congr (.eqRefl _) (constant_one_product d zero).eqSymm,
    paired_products f qone g h d x zero y z ?_]
  have qi : inst2 (qone : PTm 2) (var 0) (Syn.shift (zero : PTm n)) =
      (qone : PTm (n+1)) := by simp [inst2]
  rw [qi]
  exact e

#print axioms product_decompose
#print axioms extend_at
#print axioms extend_product
#print axioms shifted_product

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct
