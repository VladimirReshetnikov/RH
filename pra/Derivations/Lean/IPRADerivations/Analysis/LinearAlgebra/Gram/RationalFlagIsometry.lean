import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldFlagComparisons

/-! # Realize a common field shear in the isometry group of a trace form -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalBlockAlgebraDeterminant
open RationalBlockRank (prefix_cols field_compose)
open RationalCayley (actsAlong subst_actsAlong perpendicular perpendicular_left shear shear_linear common_action)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C G A B U V u s j h : PTm n}

def jointMotion (E a H A B U V W u j h : PTm n) :=
  let d := u*h
  let w := j*h+h
  isBlockAlgMat E a u u h W ⋏ matEq (metricGram H W d d) H d d ⋏
    isBlockAlgMat E a (j+one) u h U ⋏ isBlockAlgMat E a (j+one) u h V ⋏
    actsAlong H W A U d w ⋏ actsAlong H W B V d w

ipra_subst jointMotion [subst_isBlockAlgMat,subst_matEq,subst_metricGram,subst_actsAlong]

theorem trace_nonsingular {T : PTm n}
    (trace : Γ ⊢[PRAAx] nonzero (determinant T h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h))) :
    Γ ⊢[PRAAx] nonzero (determinant (traceForm T G u h) (u*h)) :=
  nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr
    (.andI (value_power two _ u prime_two trace).andE₁ nz)) (determinant_traceForm T G u h)

theorem motion_of_shear (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (pos : Γ ⊢[PRAAx] lt j s)
    (both : Γ ⊢[PRAAx] fieldShear E a A B U V u j h) :
    let d := u*h
    let H := traceForm (basisTraceGram E C h) G u h
    let W := shear H (matMul A U d (j*h+h) d) d
    (Γ ⊢[PRAAx] perpendicular H A A d (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B d (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] jointMotion E a H A B U V W u j h) := by
  intro d H W pa pb
  have small : Γ ⊢[PRAAx] le (j+one) s := le_congr (succ_eq_add_one j) (.eqRefl _) pos
  have width : Γ ⊢[PRAAx] j*h+h ≐ (j+one)*h := by ipra_ring
  have fit := le_congr width.eqSymm (.eqRefl _) (mul_le_mul_right h small)
  have prefixA := prefix_cols lin (le_trans small (le_add_right s one))
  have product := field_compose star.andE₁.andE₁ prefixA both.andE₁
    (.eqRefl (u*h)) width (.eqRefl (u*h))
  have linear := shear_linear star trace form.andE₁ nz product
  have sym := traceForm_symmetric_of_blockHermitian E a C u h G star form
  have action := common_action sym (trace_nonsingular trace nz) (le_trans fit (le_add_right _ h))
    (perpendicular_left fit pa) (perpendicular_left fit pb) both.andE₂.andE₂
  exact .andI linear (.andI action.andE₁ (.andI both.andE₁ (.andI both.andE₂.andE₁ action.andE₂)))

#print axioms trace_nonsingular
#print axioms motion_of_shear

end LeanProofs.IPRA.Analysis.RationalTailSystem
