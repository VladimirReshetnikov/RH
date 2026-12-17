import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Products of embedded rectangular rational matrices

It suffices that the Gaussian tables have the right entries on their
specified rectangles. Their codes may differ from the tables constructed
by the rational embedding, and the inner dimension may be zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityCells)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalGaussianEmbedding (embed embed_equal embed_eq_iff embed_canonical subst_embed)
open RationalArgmin (rationalEq)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)
open private identity_entry from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B T U m k s i j : PTm n}

def embedRow (A T k i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    embed (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ cell (Syn.shift T) (Syn.shift i) (var 0))

/-- On the first m rows and k columns, T is the Gaussian embedding of A. -/
def embeds (A T m k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ embedRow (Syn.shift A) (Syn.shift T) (Syn.shift k) (var 0))

ipra_subst embedRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst embeds [Syn.subst_shift, Syn.shift_subst]

theorem at_cell (h : Γ ⊢[PRAAx] embeds A T m k) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j k) : Γ ⊢[PRAAx] embed (cell A i j) ≐ cell T i j := by
  have row : Γ ⊢[PRAAx] embedRow A T k i := by ipra_elim h at i with [hi] using [embeds]
  ipra_elim row at j with [hj] using [embedRow]

theorem product_cell (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] embed (cell (matMul A B m k s) i j) ≐ cell (rightMap T U m k s) i j := by
  refine (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine scalar_dot_congr_cells _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [ht] with [ha, hi] using [subst_matrix]
    exact (matrix_lookup _ _ _ _ _ hi ht).eqTrans (at_cell ha hi ht)
  · ipra_enter [ht] with [hb, hj] using [subst_matrix]
    exact (matrix_lookup _ _ _ _ _ ht hj).eqTrans (at_cell hb ht hj)

theorem product (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k s) :
    Γ ⊢[PRAAx] embeds (matMul A B m k s) (rightMap T U m k s) m s := by
  unfold embeds embedRow
  ipra_enter [hi, hj] with [ha, hb] using [subst_matMul, subst_rightMap]
  exact product_cell ha hb hi hj

/-- Gaussian identity certificates use recoded entries. Embeddings already
have canonical codes, so the certificate reflects rational equality. -/
theorem identity_at (ha : Γ ⊢[PRAAx] embeds A T m m) (h : Γ ⊢[PRAAx] identityCells T m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell (identityMat m) i j) := by
  refine (embed_eq_iff _ _).iffMp ((recode_eq _ (embed_canonical _)).eqSymm.eqTrans
    ((recode_congr (at_cell ha hi hj)).eqTrans (Prf.eqTrans ?_ (identity_entry hi hj).eqSymm)))
  have row : Γ ⊢[PRAAx] identityRow T m i := by ipra_elim h at i with [hi] using [identityCells]
  ipra_elim row at j with [hj] using [identityRow]

theorem identity (ha : Γ ⊢[PRAAx] embeds A T m m) (h : Γ ⊢[PRAAx] identityCells T m) :
    Γ ⊢[PRAAx] matEq A (identityMat m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [ha, h] using [subst_identityMat]
  exact identity_at ha h hi hj

theorem embedded_identity (ha : Γ ⊢[PRAAx] embeds A T m m)
    (h : Γ ⊢[PRAAx] matEq A (identityMat m) m m) : Γ ⊢[PRAAx] identityCells T m := by
  unfold identityCells identityRow
  ipra_enter [hi, hj] with [ha, h] using [subst_identityMat]
  have eq := (at_cell ha hi hj).eqSymm.eqTrans
    ((embed_equal _ _ (matEq_at h hi hj)).eqTrans (identity_entry hi hj))
  exact (recode_congr eq).eqTrans (recode_eq _ (delta_canonical _ _))

theorem right_inverse (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k m)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U m k m) m) :
    Γ ⊢[PRAAx] matEq (matMul A B m k m) (identityMat m) m m :=
  identity (product ha hb) h

theorem embedded_right_inverse (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k m)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m k m) (identityMat m) m m) :
    Γ ⊢[PRAAx] identityCells (rightMap T U m k m) m :=
  embedded_identity (product ha hb) h

#print axioms product
#print axioms right_inverse
#print axioms embedded_right_inverse

end LeanProofs.IPRA.Analysis.RationalGaussianProduct
