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
open LeanProofs.IPRA.Foundations.Table (coordinateTable coordinate_at subst_coordinateTable)
open GaussianRightMapCode (coordinate_right_map right_map_congr right_map_copy)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityCells)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalGaussianEmbedding (embed embed_equal embed_eq_iff embed_canonical subst_embed)
open RationalArgmin (rationalEq)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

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
  ipra_specialize h at i as row with [hi] using [embeds]
  ipra_elim row at j with [hj] using [embedRow]

/-- Only the chosen Gaussian rectangle participates in the embedding. -/
theorem embeds_iff (A T m k : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (matrix A m k ≐ coordinateTable T m k) (embeds A T m k) := by
  refine .andI ?_ ?_
  · ipra_enter [h]
    unfold embeds embedRow
    ipra_enter [hi,hj] with [h] using [subst_matrix, subst_coordinateTable]
    exact (matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((cell_congr h (.eqRefl _) (.eqRefl _)).eqTrans (coordinate_at _ _ _ hi hj))
  · ipra_enter [h]
    ipra_table_ext [hi,hj] with [h] using [subst_embeds, subst_matrix, subst_coordinateTable]
    exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
      ((at_cell h hi hj).eqTrans (coordinate_at _ _ _ hi hj).eqSymm)

/-- Arbitrary representatives give exactly the same product code. -/
theorem product_code (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k s) :
    Γ ⊢[PRAAx] matrix (matMul A B m k s) m s ≐ rightMap T U m k s :=
  (matrix_matMul A B m k s).eqTrans
    ((right_map_congr m k s ((embeds_iff _ _ _ _).iffMpr ha)
      ((embeds_iff _ _ _ _).iffMpr hb)).eqTrans (right_map_copy _ _ _ _ _))

theorem product_cell (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] embed (cell (matMul A B m k s) i j) ≐ cell (rightMap T U m k s) i j := by
  exact (matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
    (cell_congr (product_code ha hb) (.eqRefl _) (.eqRefl _))

theorem product (ha : Γ ⊢[PRAAx] embeds A T m k) (hb : Γ ⊢[PRAAx] embeds B U k s) :
    Γ ⊢[PRAAx] embeds (matMul A B m k s) (rightMap T U m k s) m s := by
  exact (embeds_iff _ _ _ _).iffMp ((product_code ha hb).eqTrans (coordinate_right_map _ _ _ _ _).eqSymm)

/-- Gaussian identity certificates use recoded entries. Embeddings already
have canonical codes, so the certificate reflects rational equality. -/
theorem identity_at (ha : Γ ⊢[PRAAx] embeds A T m m) (h : Γ ⊢[PRAAx] identityCells T m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell (identityMat m) i j) := by
  refine (embed_eq_iff _ _).iffMp ((recode_eq _ (embed_canonical _)).eqSymm.eqTrans
    ((recode_congr (at_cell ha hi hj)).eqTrans (Prf.eqTrans ?_ (embed_identity_entry hi hj).eqSymm)))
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
    ((embed_equal _ _ (matEq_at h hi hj)).eqTrans (embed_identity_entry hi hj))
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
