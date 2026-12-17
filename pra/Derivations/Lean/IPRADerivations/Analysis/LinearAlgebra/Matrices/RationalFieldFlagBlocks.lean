import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagProjectionChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPrefixCollision

/-! # Field structure of the adjacent trace test and both shear coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockPartitions (upper lower subst_upper subst_lower)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B u v t h x y z j w L S P W : PTm n}

namespace RationalBlockRank

theorem field_compose (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u t h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a t v h B)
    (rows : Γ ⊢[PRAAx] x ≐ u*h) (mid : Γ ⊢[PRAAx] y ≐ t*h) (cols : Γ ⊢[PRAAx] z ≐ v*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u v h (matMul A B x y z) := by
  ipra_rw [rows,mid,cols] using [subst_isBlockAlgMat,subst_matMul]
  exact isBlockAlgMat_matMul alg ha hb

theorem upper_field (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (rows : Γ ⊢[PRAAx] x ≐ u*h) (cols : Γ ⊢[PRAAx] y ≐ v*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u (u+v) h (upper x y) := by
  ipra_rw [rows,cols] using [subst_isBlockAlgMat,subst_upper]
  exact hcat_field (isBlockAlgMat_id _ _ _ _ alg) (isBlockAlgMat_zero _ _ _ _ _)

theorem lower_field (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (rows : Γ ⊢[PRAAx] x ≐ u*h) (cols : Γ ⊢[PRAAx] y ≐ v*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a v (u+v) h (lower x y) := by
  ipra_rw [rows,cols] using [subst_isBlockAlgMat,subst_lower]
  exact hcat_field (isBlockAlgMat_zero _ _ _ _ _) (isBlockAlgMat_id _ _ _ _ alg)

theorem column_field (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (pos : Γ ⊢[PRAAx] lt t v) (width : Γ ⊢[PRAAx] w ≐ t*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u one h (subMat A zero w (u*h) h) := by
  have row := le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl (Γ := Γ) u)
  have col := le_congr (succ_eq_add_one t) (.eqRefl v) pos
  have slice := slice_in_field ha row col
  ipra_rw [zero_mul h,one_mul h,← width] at slice using [subst_isBlockAlgMat,subst_subMat]
  exact slice

end RationalBlockRank

namespace RationalTailSystem

open RationalBlockRank (field_compose lower_field column_field)

theorem next_field (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat E a u u h L)
    (hs : Γ ⊢[PRAAx] isBlockAlgMat E a (j+one) (j+one+(j+one)) h S)
    (pos : Γ ⊢[PRAAx] lt (j+one) v) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u (j+one+(j+one)) h (nextRows L A S (u*h) (j*h) h) := by
  have width : Γ ⊢[PRAAx] j*h+h ≐ (j+one)*h := by ipra_ring
  have cols : Γ ⊢[PRAAx] j*h+h+(j*h+h) ≐ (j+one+(j+one))*h := by ipra_ring
  have single := (one_mul (Γ := Γ) h).eqSymm
  have D := column_field ha pos width
  have H := lower_field alg (Prf.eqRefl (j*h)) single
  have T := field_compose alg hl D (.eqRefl _) (.eqRefl _) single
  have R := field_compose alg T H (.eqRefl _) single width
  exact field_compose alg R hs (.eqRefl _) width cols

theorem shear_field (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hs : Γ ⊢[PRAAx] isBlockAlgMat E a t (t+t) h S)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a (t+t) (t+t) h P)
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E a (t+t) u h W)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat E a u u h L)
    (width : Γ ⊢[PRAAx] w ≐ t*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a t u h (shearRows S P W L (u*h) w) := by
  have cols : Γ ⊢[PRAAx] w+w ≐ (t+t)*h := by ipra_rw [width]; ipra_ring
  have Z := field_compose alg hp hw cols cols (.eqRefl _)
  have X := field_compose alg hs Z width cols (.eqRefl _)
  exact field_compose alg X hl width (.eqRefl _) (.eqRefl _)

#print axioms RationalBlockRank.field_compose
#print axioms RationalBlockRank.upper_field
#print axioms RationalBlockRank.lower_field
#print axioms RationalBlockRank.column_field
#print axioms next_field
#print axioms shear_field

end RationalTailSystem
end LeanProofs.IPRA.Analysis
