import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskRestriction

/-! # Preserve a common denominator under isometric packing

Transport an orthonormal factor of a projector through an integral
coordinate inclusion or tensor it with an identity matrix. Both
operations preserve every valid denominator for the original factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (transpose_identityMat)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect subst_integerRect integer_kron integer_identity integer_at
  integer_mul integer_rect_of_matEq)
open RationalIsometricFactor (pack_columns)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq transpose_matKron
  product_id_right matKron_id matKron_scale_left)
open RationalLocalInversion (scaleMat subst_scaleMat wellFormedRect_scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q w : PTm 2} {A B V S c s J N z t : PTm n}

def scaledFrame (V A c N s : PTm n) :=
  integerRect (scaleMat c V N s) N s ⋏
    matEq (matMul (transpose V N s) V s N s) (identityMat s) s s ⋏
    matEq (matMul V (transpose V N s) N s N) A N N

ipra_subst scaledFrame [subst_integerRect,subst_scaleMat,subst_matEq,subst_matMul,subst_transpose,
  subst_identityMat]

theorem integer_rows (he : Γ ⊢[PRAAx] embeds p q J N z) :
    Γ ⊢[PRAAx] integerRect (rows p J N z) J N := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [he] using [subst_denominatorOf,subst_cell,subst_rows,subst_embeds]
  ipra_scope [i,j] sh Δ shifting [N,z]
  exact (denominatorOf_congr (rows_at p N' z' j hi)).eqTrans
    (integer_at (integer_identity _) (embeds_at he hi).andE₁ hj)

theorem pack_frame
    (int : Γ ⊢[PRAAx] integerRect S J N)
    (iso : Γ ⊢[PRAAx] matEq (matMul S (transpose S J N) J N J) (identityMat J) J J)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose S J N) B N J J) S N J N) A N N)
    (frame : Γ ⊢[PRAAx] scaledFrame V B c J s) :
    Γ ⊢[PRAAx] scaledFrame (matMul (transpose S J N) V N J s) A c N s :=
  .andI (integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (integer_mul (integer_transpose int) frame.andE₁))
    (pack_columns iso eq frame.andE₂.andE₁ frame.andE₂.andE₂)

theorem extend_frame (he : Γ ⊢[PRAAx] embeds p q J N z)
    (out : Γ ⊢[PRAAx] included w p J t z) (back : Γ ⊢[PRAAx] covered w p q J N t z)
    (proj : Γ ⊢[PRAAx] orthProjector (identityMat N) (cut (sgB w) A N t) N)
    (eq : Γ ⊢[PRAAx] matEq (restriction p A J N z) B J J)
    (frame : Γ ⊢[PRAAx] scaledFrame V B c J s) :
    Γ ⊢[PRAAx] scaledFrame (matMul (columns p J N z) V N J s) (cut (sgB w) A N t) c N s :=
  pack_frame (integer_rows he) (rows_columns he) (restriction_projector he out back proj).andE₂.andE₂
    (.andI frame.andE₁ (.andI frame.andE₂.andE₁ (matEq_trans frame.andE₂.andE₂ (matEq_symm eq))))

def frameCopies (V N s C : PTm n) := matKron V (identityMat C) N s C C

ipra_subst frameCopies [subst_matKron,subst_identityMat]

theorem copies_transpose (V N s C : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (frameCopies V N s C) (N*C) (s*C))
      (frameCopies (transpose V N s) s N C) (s*C) (N*C) :=
  matEq_trans (transpose_matKron _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (transpose_identityMat _))

theorem copies_gram (C : PTm n)
    (g : Γ ⊢[PRAAx] matEq (matMul (transpose V N s) V s N s) (identityMat s) s s) :
    let W := frameCopies V N s C
    Γ ⊢[PRAAx] matEq (matMul (transpose W (N*C) (s*C)) W (s*C) (N*C) (s*C))
      (identityMat (s*C)) (s*C) (s*C) :=
  matEq_trans (matMul_congr_left _ _ _ _ (copies_transpose _ _ _ _))
    (matEq_trans (product_id_right _ _ _ _ _ _)
      (matEq_trans (matKron_congr_matEq g (matEq_refl _ _ _)) (matKron_id _ _)))

theorem copies_range (C : PTm n)
    (g : Γ ⊢[PRAAx] matEq (matMul V (transpose V N s) N s N) A N N) :
    let W := frameCopies V N s C
    Γ ⊢[PRAAx] matEq (matMul W (transpose W (N*C) (s*C)) (N*C) (s*C) (N*C))
      (frameCopies A N N C) (N*C) (N*C) :=
  matEq_trans (matMul_congr_right _ _ _ _ (copies_transpose _ _ _ _))
    (matEq_trans (product_id_right _ _ _ _ _ _) (matKron_congr_matEq g (matEq_refl _ _ _)))

theorem copies_frame (C : PTm n) (frame : Γ ⊢[PRAAx] scaledFrame V A c N s) :
    Γ ⊢[PRAAx] scaledFrame (frameCopies V N s C) (frameCopies A N N C) c (N*C) (s*C) :=
  .andI (integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (matKron_scale_left _ _ _ _ _ _ _)) (integer_kron frame.andE₁ (integer_identity _)))
    (.andI (copies_gram C frame.andE₂.andE₁) (copies_range C frame.andE₂.andE₂))

#print axioms integer_rows
#print axioms pack_frame
#print axioms extend_frame
#print axioms copies_frame

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
