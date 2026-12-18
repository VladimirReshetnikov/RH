import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Selection and insertion of a list of coordinates

For an embedding of J coordinates into N, select those rows of the
identity. Its transpose inserts a column vector in the named positions.
The two products read the corresponding rows and columns of a matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalPermutationMatrix (selectRows subst_selectRows select_at select_row)
open RationalRowSpanGaussianEmbedding (combination_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm 2} {J N z i j k : PTm n}

def rows (p : PTm 2) (J N z : PTm n) := selectRows p J z (identityMat N)
def columns (p : PTm 2) (J N z : PTm n) := transpose (rows p J N z) J N

def restriction (p : PTm 2) (A J N z : PTm n) :=
  matMul (matMul (rows p J N z) A J N N) (columns p J N z) J N J

ipra_subst rows [subst_selectRows,subst_identityMat]
ipra_subst columns [subst_transpose,subst_rows]
ipra_subst restriction [subst_matMul,subst_rows,subst_columns]

theorem rows_at (p : PTm 2) (N z j : PTm n) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] cell (rows p J N z) i j ≐ cell (identityMat N) (inst2 p i z) j :=
  select_at _ _ _ _ hi

theorem columns_at (p : PTm 2) (z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] cell (columns p J N z) i j ≐ cell (identityMat N) (inst2 p j z) i :=
  (transpose_lookup _ _ _ _ _ hi hj).eqTrans (rows_at p _ _ _ hj)

theorem select_left (A : PTm n) (h : Γ ⊢[PRAAx] embeds p q J N z)
    (hi : Γ ⊢[PRAAx] lt i J) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rows p J N z) A J N k) i j) (cell A (inst2 p i z) j) := by
  have b := (embeds_at h hi).andE₁
  refine rationalEq_trans (rationalEq_of_eq ?_) (matEq_at (matMul_id_left A N k) b hj)
  exact (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((combination_congr (.eqRefl _) (.eqRefl _) (select_row p z (identityMat N) hi) (.eqRefl _)).eqTrans
      (matMul_cell _ _ _ _ _ _ _ b hj).eqSymm)

theorem select_right (A : PTm n) (h : Γ ⊢[PRAAx] embeds p q J N z)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (columns p J N z) k N J) i j) (cell A i (inst2 p j z)) := by
  have b := (embeds_at h hj).andE₁
  have back := matEq_trans (Γ := Γ) (transpose_matMul _ (columns p J N z) _ _ _)
    (matMul_congr_left (transpose A k N) J N k (transpose_transpose (rows p J N z) J N))
  refine rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi).eqSymm)
    (rationalEq_trans (matEq_at back hj hi) ?_)
  exact rationalEq_trans (select_left _ h hj hi) (rationalEq_of_eq (transpose_lookup _ _ _ _ _ b hi))

theorem restriction_at (A : PTm n) (h : Γ ⊢[PRAAx] embeds p q J N z)
    (hi : Γ ⊢[PRAAx] lt i J) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] rationalEq (cell (restriction p A J N z) i j) (cell A (inst2 p i z) (inst2 p j z)) :=
  rationalEq_trans (select_right _ h hi hj) (select_left _ h hi (embeds_at h hj).andE₁)

theorem rows_columns (h : Γ ⊢[PRAAx] embeds p q J N z) :
    Γ ⊢[PRAAx] matEq (matMul (rows p J N z) (columns p J N z) J N J) (identityMat J) J J := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_embeds,subst_rows,subst_columns,subst_matMul,subst_identityMat,
    subst_rationalEq,subst_cell]
  have a := embeds_at h hi
  have b := embeds_at h hj
  refine rationalEq_trans (select_left _ h hi hj)
    (rationalEq_of_eq ((columns_at _ _ a.andE₁ hj).eqTrans ?_))
  ipra_scope [i,j] sh Δ shifting [z]
  ipra_cases eq_or_ne i j as [e,ne] with [hi,hj,a,b]
  · exact (identityMat_diag _ _ _ b.andE₁ a.andE₁ (congrInst2 _ e.eqSymm (.eqRefl _))).eqTrans
      (identityMat_diag _ _ _ hi hj e).eqSymm
  refine (identityMat_off _ _ _ b.andE₁ a.andE₁ ?_).eqTrans (identityMat_off _ _ _ hi hj ne).eqSymm
  ipra_enter [eq] with [a,b,ne]
  exact ne.impE (a.andE₂.eqSymm.eqTrans ((congrInst2 q eq.eqSymm (.eqRefl _)).eqTrans b.andE₂))

#print axioms rows_columns
#print axioms restriction_at

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
