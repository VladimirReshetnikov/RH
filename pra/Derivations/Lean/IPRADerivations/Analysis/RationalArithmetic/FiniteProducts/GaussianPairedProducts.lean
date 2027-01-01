import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! # Multiplying pointwise identities with four independent inputs -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired_products (f g h k : PTm 2) (N x y u v : PTm n)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qmul (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)) ≐
      qmul (inst2 h (var 0) (Syn.shift u)) (inst2 k (var 0) (Syn.shift v)))) :
    Γ ⊢[PRAAx] qmul (qprod f N x) (qprod g N y) ≐ qmul (qprod h N u) (qprod k N v) := by
  ipra_induct_upto N using [subst_qmul,subst_qprod]
  · exact (qmul_congr (product_zero _ _) (product_zero _ _)).eqTrans
      (qmul_congr (product_zero _ _) (product_zero _ _)).eqSymm
  · ipra_step [ih,hi] using [subst_qmul,subst_qprod]
    refine (qmul_congr (product_succ _ _ _) (product_succ _ _ _)).eqTrans ?_
    refine (qmul_shuffle _ _ _ _).eqTrans ((qmul_congr ih (e.allOpen.wk2.impE hi)).eqTrans ?_)
    exact (qmul_shuffle _ _ _ _).eqTrans
      (qmul_congr (product_succ _ _ _).eqSymm (product_succ _ _ _).eqSymm)

#print axioms paired_products

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct
