import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductCrossBound
import IPRADerivations.Core.RewriteTactics

/-! # Extending a weighted product comparison by an unweighted tail

After the prefix the two natural weights stay fixed. Each remaining
row only needs the ordinary comparison 0 ≤ f ≤ g. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedInteger (natCode_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cross_same {f g : PTm n} (T r : PTm n)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero f) (h : Γ ⊢[PRAAx] rationalLE f g) :
    Γ ⊢[PRAAx] cross f g T T r :=
  .andI pos (multiply_monotone_right _ _ _ (natCode_nonnegative _) h)

theorem cross_tail (F G : PTm 2) (N M y R T r : PTm n)
    (first : Γ ⊢[PRAAx] cross (product F N y) (product G N y) R T r)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      cross (inst2 F (Syn.shift N + var 0) (Syn.shift y))
        (inst2 G (Syn.shift N + var 0) (Syn.shift y)) one one (Syn.shift r))) :
    Γ ⊢[PRAAx] cross (product F (N+M) y) (product G (N+M) y) R T r := by
  ipra_induct_upto M (⟨trivial,trivial⟩) using [subst_cross,subst_product]
  · ipra_rw [add_zero] using [subst_cross,subst_product]
    exact first
  · ipra_step [ih,hi] using [subst_cross,subst_product]
    ipra_rw [add_succ] using [subst_cross,subst_product]
    exact cross_congr (product_succ F _ _).eqSymm (product_succ G _ _).eqSymm
      (Common.mul_one_right _) (Common.mul_one_right _) (cross_mul ih (rows.allOpen.wk2.impE hi))

#print axioms cross_same
#print axioms cross_tail

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
