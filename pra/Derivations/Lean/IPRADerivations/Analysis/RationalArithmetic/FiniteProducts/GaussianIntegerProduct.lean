import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! A finite product of embedded real integers is an embedded integer. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isIntCell_qprod (f : PTm 2) (m x : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ isIntCell (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] isIntCell (qprod f m x) := by
  ipra_induct_upto m (⟨trivial,trivial⟩) using [subst_isIntCell,subst_qprod]
  · exact isIntCell_congr (product_zero f x).eqSymm isIntCell_qone
  · ipra_step [ih,hi] using [subst_isIntCell,subst_qprod]
    refine isIntCell_congr (product_succ f _ _).eqSymm (isIntCell_qmul ih ?_)
    exact hf.allOpen.wk.wk.impE hi

#print axioms isIntCell_qprod

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
