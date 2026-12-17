import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector

/-! # A reducing column space has a commuting orthogonal projector

The actions on the columns may use arbitrary right factors. In particular,
the columns can be dependent and the two factors need not be transposes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes)
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (projects image)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U V T m k : PTm n}

theorem invariant_range {G B P : PTm n} (pr : Γ ⊢[PRAAx] projects G W B P m k)
    (h : Γ ⊢[PRAAx] matEq (matMul U W m m k) (matMul W V m k k) m k) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul U P m m m) m m m) (matMul U P m m m) m m := by
  have span := matEq_trans (matMul_congr_right U m m m (matEq_symm pr.andE₂.andE₁))
    (matEq_trans (matEq_symm (matMul_assoc U W B m m k m))
      (matEq_trans (matMul_congr_left B m k m h) (matMul_assoc W V B m k k m)))
  exact matEq_trans (matMul_congr_right P m m m span)
    (matEq_trans (fixes_product _ pr.andE₂.andE₂) (matEq_symm span))

private theorem transpose_product {A B C D : PTm n}
    (ha : Γ ⊢[PRAAx] matEq (transpose A m m) C m m)
    (hb : Γ ⊢[PRAAx] matEq (transpose B m m) D m m) :
    Γ ⊢[PRAAx] matEq (transpose (matMul A B m m m) m m) (matMul D C m m m) m m :=
  matEq_trans (transpose_matMul A B m m m)
    (matEq_trans (matMul_congr_left _ m m m hb) (matMul_congr_right _ m m m ha))

theorem commutes_selected
    (h : Γ ⊢[PRAAx] matEq (matMul U W m m k) (matMul W V m k k) m k)
    (ht : Γ ⊢[PRAAx] matEq (matMul (transpose U m m) W m m k) (matMul W T m k k) m k) :
    Γ ⊢[PRAAx] commutes (selectedProjector (identityMat m) W m k) U m := by
  let P := selectedProjector (identityMat m) W m k
  have pr := image W k (sym (Γ := Γ) m) (pivots m)
  have star := matEq_trans (matEq_symm (matMul_id_right (transpose P m m) m m))
    (matEq_trans (matEq_symm pr.andE₁.andE₂) (matMul_id_left P m m))
  have left := transpose_product (transpose_transpose U m m) star
  have both := transpose_product star left
  have back := transpose_congr_matEq (invariant_range pr ht)
  exact matEq_trans (matEq_symm left) (matEq_trans (matEq_symm back)
    (matEq_trans both (matEq_trans (matMul_assoc P U P m m m m) (invariant_range pr h))))

#print axioms invariant_range
#print axioms commutes_selected

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
