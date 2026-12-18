import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic

/-!
# Horner evaluation respects equality of rational matrices

-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m X Y N : PTm n}

namespace RationalMatrixHorner

theorem point_congr (x t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] matEq X Y m m) :
    Γ ⊢[PRAAx] matEq (point m N x X t) (point m N x Y t) m m := by
  ipra_binduct t using [subst_matEq,subst_point]
  · exact matEq_trans (point_zero m x X hN) (matEq_symm (point_zero m x Y hN))
  · ipra_step [ih] with [hN,e] using [subst_matEq,subst_point]
    ipra_scope k sh _
    refine matEq_trans (matEq_of_eq (point_step (sh m) (sh x) (sh X) k hN))
      (matEq_trans ?_ (matEq_symm (matEq_of_eq (point_step (sh m) (sh x) (sh Y) k hN))))
    exact matAdd_congr_matEq (matEq_refl _ _ _) (matEq_trans (matMul_congr_left _ _ _ _ ih)
      (matMul_congr_right _ _ _ _ e))

#print axioms point_congr

end RationalMatrixHorner

end LeanProofs.IPRA.Analysis
