import IPRADerivations.Algebra.QuadraticMatrixProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Evaluating quadratic matrix entries at zero

For the relation ω² = bω, taking constant coefficients respects
multiplication. We use this evaluation to read scalar identities
that are valid for arbitrary quadratic parameters. -/

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.QBody (terms termArgs terms_at product)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianSignedAction (code)
open GaussianSignedScalar (signed_congr signed_mul signed_sum)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMatrixAlgebra (matMul matMul_cell_embedding)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalSignedInteger (normalize_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r i j : PTm n}

private def constantBody (A : QBody) : PTm 3 :=
  normalize (A.re.val (var 1) (pairT (var 0) (var 2))) one

def projection (A : QBody) (m r x : PTm n) := table (constantBody A) m r x

ipra_subst projection [subst_table]

theorem projection_at (A : QBody) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (projection A m r x) i j ≐ normalize (A.cell i j x).re one := by
  ipra_table hi hj [constantBody,subst_normalize,QBody.cell,QBody.val,ZB.subst_val,subst_pairT]

private theorem projected_entry (A : QBody) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (matrix (projection A m r x) m r) i j ≐ code (A.cell i j x).re :=
  (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    (embed_congr ((projection_at A x hi hj).eqTrans (normalize_one _)))

private theorem constant_term (A B : QBody) (b : ZT n) (i j x y l : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((terms A B).val l (termArgs (ZT.ofNat zero) b i j x y)).re
      ((A.cell i l x).re * (B.cell l j y).re) := by
  refine ZT.eq_trans (terms_at A B (ZT.ofNat zero) b i j x y l).andE₁ ?_
  ipra_lc [QT.mul,ZT.ofNat]

theorem projection_product (A B : QBody) (b : ZT n) (k x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] embed (cell (matMul (projection A m k x) (projection B k r y) m k r) i j) ≐
      code (product A B (ZT.ofNat zero) b k i j x y).re := by
  refine (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (signed_sum scalarBody (terms A B).re.pos (terms A B).re.neg k _
      (termArgs (ZT.ofNat zero) b i j x y) ?_)
  ipra_enter [hl] with [hi,hj] using [subst_scalarData,subst_matrix,subst_projection,
    termArgs,subst_args,subst_pairT,ZT.subst_ofNat,PTm.subst_zero]
  ipra_scope l sh Δ
  have c := constant_term (Γ := Δ) A B (liftZ b)
    (sh i) (sh j) (sh x) (sh y) l
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (projected_entry A _ hi hl) (projected_entry B _ hl hj)).eqTrans
      ((signed_mul _ _ _ _).eqTrans (signed_congr (ZT.eq_symm c))))

#print axioms subst_projection
#print axioms projection_at
#print axioms projection_product

end LeanProofs.IPRA.Analysis.RationalQuadratic
