import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-! # Products of Gaussian rationals on the real axis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct

open_ipra
open RationalGaussianEmbedding (axis subst_axis axis_one axis_multiply axis_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_axis (A : PTm 2) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      axis (inst2 A (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] axis (qprod A N y) := by
  ipra_induct_upto N (by trivial) using [subst_axis,subst_qprod]
  · exact axis_congr (product_zero _ _).eqSymm axis_one
  · ipra_step [ih,hi] using [subst_axis,subst_qprod]
    exact axis_congr (product_succ _ _ _).eqSymm
      (axis_multiply _ _ ih (h.allOpen.wk.wk.impE hi))

#print axioms product_axis

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct
