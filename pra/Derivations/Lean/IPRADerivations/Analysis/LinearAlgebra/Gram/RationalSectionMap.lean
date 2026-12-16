import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphLinearity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartField

/-! # Block linearity of the isometry obtained by solving the frame equations

The graph and the section can be expressed in rational dimensions,
even when the graph descends to a smaller algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat subst_zeroMat subst_matAdd)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h A B R X b d r H L u w : PTm n}

theorem section_map (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (cols : Γ ⊢[PRAAx] u*h ≐ b) (rows : Γ ⊢[PRAAx] w*h ≐ r)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u d h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u d h B)
    (hr : Γ ⊢[PRAAx] isBlockAlgMat E a w d h R)
    (bal : Γ ⊢[PRAAx] balance H H A B R L b (d*h) r)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (inv : Γ ⊢[PRAAx] matEq (matMul (ratInv (matMul A X b (d*h) b) b)
      (matMul A X b (d*h) b) b b b) (identityMat b) b b)
    (rx : Γ ⊢[PRAAx] matEq (matMul R X r (d*h) b) (zeroMat r b) r b) :
    let V := ratInv (matMul A X b (d*h) b) b
    let U := induced B X V b (d*h)
    let K := errorMap H B L X V b (d*h) r
    Γ ⊢[PRAAx] represents H H U K A B R b (d*h) r ⋏ isBlockAlgMat E a u u h U := by
  intro V U K
  have ax := matEq_refl (Γ := Γ) (matMul A X b (d*h) b) b b
  have map := of_lift bal nz ax rx inv
  have sec := graph_section ax rx inv
  refine .andI map (graph_linear (K := K) (X := matMul X V (d*h) b b) comm ha hb hr ?_ ?_ ?_)
  · ipra_rw [cols,rows] using [subst_matEq,subst_matMul,subst_matAdd]
    exact map.andE₂
  · ipra_rw [cols] using [subst_matEq,subst_matMul,subst_identityMat]
    exact sec.andE₁
  · ipra_rw [cols,rows] using [subst_matEq,subst_matMul,subst_zeroMat]
    exact sec.andE₂

#print axioms section_map

end LeanProofs.IPRA.Analysis.RationalMetricGraph
