import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFiberProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct

/-! # Cutting an orthogonal projector by a set of coordinates

The coordinates are specified by a natural weight fixed by squaring.
A matrix supported on pairs with equal weight commutes with the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode_congr natCode_multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_zero_left)
open RationalFiberProjector (fibers intertwines)
open RationalGramDiagonal (weightList weight_read subst_weightList)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector orthProjector_product)
open private transpose_diagMat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {N z A : PTm n} {w : PTm 2}

def indicator (w : PTm 2) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let t := inst2 w (var 0) (Syn.shift z)
    t*t ≐ t)

def mask (w : PTm 2) (N z : PTm n) := diagMat N (weightList w N z)
def cut (w : PTm 2) (A N z : PTm n) := matMul A (mask w N z) N N N

ipra_subst indicator [Syn.subst_shift,Syn.shift_subst,subst_inst2]
ipra_subst mask [subst_diagMat,subst_weightList]
ipra_subst cut [subst_matMul,subst_mask]

theorem indicator_at {j : PTm n} (bit : Γ ⊢[PRAAx] indicator w N z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 w j z * inst2 w j z ≐ inst2 w j z := by
  ipra_elim bit at j with [hj] using [indicator,subst_inst2]

theorem orthogonal_of_symmetric (h : Γ ⊢[PRAAx] RationalIndependentColumns.idempotent A N)
    (sym : Γ ⊢[PRAAx] RationalSymmetricFactorization.symmetric A N) :
    Γ ⊢[PRAAx] orthProjector (identityMat N) A N :=
  .andI h (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matEq_trans (matMul_id_right _ _ _)
    (RationalPositiveDefiniteInverse.symmetric_to_matEq_transpose sym))))

theorem mask_orthogonal (bit : Γ ⊢[PRAAx] indicator w N z) :
    Γ ⊢[PRAAx] orthProjector (identityMat N) (mask w N z) N := by
  refine .andI ?_ (matEq_trans (matMul_id_left _ _ _)
    (matEq_symm (matEq_trans (matMul_id_right _ _ _) (transpose_diagMat _ _))))
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [bit] using [subst_rationalEq,subst_cell,subst_matMul,
    subst_mask,subst_indicator]
  ipra_scope [i,j] sh Δ shifting [N,z]
  let d := weightList w N' z'
  refine rationalEq_trans (matMul_diag_right _ d _ _ _ _ hi hj) (rationalEq_of_eq ?_)
  ipra_cases eq_or_ne i j as [hit,miss] with [bit,hi,hj]
  · have id := indicator_at bit hj
    have e := (diagMat_diag _ d _ _ hi hj hit).eqTrans
      ((weight_read w _ _ _ hi).eqTrans (natCode_congr (congrInst2 w hit (.eqRefl _))))
    exact (multiply_congr e (weight_read w _ _ _ hj)).eqTrans ((natCode_multiply _ _).eqTrans
      ((natCode_congr id).eqTrans e.eqSymm))
  have e := diagMat_off _ d _ _ hi hj miss
  exact (multiply_congr e (.eqRefl _)).eqTrans ((multiply_zero_left _).eqTrans e.eqSymm)

theorem cut_orthogonal (h : Γ ⊢[PRAAx] orthProjector (identityMat N) A N)
    (bit : Γ ⊢[PRAAx] indicator w N z) (support : Γ ⊢[PRAAx] fibers w w A N N z z) :
    Γ ⊢[PRAAx] orthProjector (identityMat N) (cut w A N z) N :=
  orthProjector_product h (mask_orthogonal bit) (matEq_symm (intertwines support))

theorem cut_nested (w : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] orthProjector (identityMat N) A N) :
    Γ ⊢[PRAAx] matEq (matMul A (cut w A N z) N N N) (cut w A N z) N N :=
  matEq_trans (matEq_symm (matMul_assoc A A (mask w N z) N N N N))
    (matMul_congr_left _ _ _ _ h.andE₁)

#print axioms orthogonal_of_symmetric
#print axioms mask_orthogonal
#print axioms cut_orthogonal
#print axioms cut_nested

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
