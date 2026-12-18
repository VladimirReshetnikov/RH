import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Division in a rational monic quotient

Solve the multiplication equation `B T = A` and read the image of the
constant basis vector. Its coefficients, reversed and normalized, give
a polynomial of degree below `m`. The first column determines the entire
multiplication action, so no inverse or quotient witness is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalMonicQuotient

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (product_lookup scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalColumnComposition (first at_first join restrict)
open RationalFullRankSolver (solve)
open RationalGaussianEmbedding (embed embed_congr embed_recode)
open RationalMonicAction (action actions subst_action)
open RationalMonicReadback (first_cell)
open RationalMonicRepresentation (read regular represented first_column)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialBuffersGaussianEmbedding (normalized subst_normalized normalized_at normalized_idempotent)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarRows (rows subst_rows row_value)
open RationalSquareComposition (lift same sameRow mul compose subst_mul trans symm refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (F A B m : PTm n) :=
  normalized (read (solve (multiplicationMatrix F B m) (multiplicationMatrix F A m) m) m) m

ipra_subst quotient [RationalMonicRepresentation.subst_read,RationalFullRankSolver.subst_solve,
  RationalMonicScalarNorm.subst_multiplicationMatrix]

theorem fixed (F A B m : PTm n) :
    Γ ⊢[PRAAx] normalized (quotient F A B m) m ≐ quotient F A B m :=
  normalized_idempotent _ _

theorem normalized_action (F C m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action F (rows (normalized C m) m) m) (action F (rows C m) m) m := by
  apply actions _ _ _ _ hm
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_scalarRows,subst_rows,subst_normalized]
  exact (RationalScalarRows.read _ _ _ hi).eqTrans ((embed_congr (normalized_at _ _ _ hi)).eqTrans
    ((embed_recode _).eqTrans (RationalScalarRows.read _ _ _ hi).eqSymm))

theorem same_of_first (F A B m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] first (action F A m) (action F B m) m) :
    Γ ⊢[PRAAx] same (action F A m) (action F B m) m := by
  apply actions _ _ _ _ hm
  apply sequences_equal_of_entries
  ipra_enter [hi] with [h] using [subst_scalarRows,subst_action]
  ipra_scope i sh Δ shifting [F,A,B,m]
  have e := at_first h (slot_range m' i hi)
  exact (row_value A' m' i hi).eqTrans ((first_cell F' A' m' i hi).eqSymm.eqTrans
    (e.eqTrans ((first_cell F' B' m' i hi).eqTrans (row_value B' m' i hi).eqSymm)))

theorem solve_action (B A m : PTm n) (reg : Γ ⊢[PRAAx] regular B m) :
    Γ ⊢[PRAAx] same (mul (lift B m) (lift (solve B A m) m) m) (lift A m) m := by
  have h := GaussianRationalTransposeRank.embedded B m reg
  unfold same sameRow
  ipra_enter [hi,hj] with [h] using [RationalFullRankSolver.subst_full,RationalFullRankSolver.subst_solve]
  ipra_scope [i,j] sh Δ shifting [B,A,m]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
    ((RationalFullRankSolver.equation B' A' m' i j h hi hj).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm))

theorem equation (F A B m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F B m) m) :
    Γ ⊢[PRAAx] same (action F A m)
      (mul (action F B m) (action F (rows (quotient F A B m) m) m) m) m := by
  let X := multiplicationMatrix F B m
  let Y := multiplicationMatrix F A m
  let T := solve X Y m
  let Q := rows (quotient F A B m) m
  have col := join (restrict (normalized_action F (read T m) m hm)) (first_column F T m)
  have law := RationalMonicAction.product F B Q m hm len hf
  have matchB := compose (symm (represented F B m hm hf hb)) (refl (action F Q m) m)
  have solved := trans (solve_action X Y m reg) (represented F A m hm hf ha)
  have firstEq := join (restrict (trans law matchB))
    (join (RationalColumnComposition.compose (lift X m) col) (restrict solved))
  exact trans (symm (same_of_first F (productRemainder F B Q m) A m hm firstEq)) law

def zeroColumn (A m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  embed (cell (Syn.shift A) (var 0) zero) ≐ qzero)

ipra_subst zeroColumn [Syn.subst_shift,Syn.shift_subst]

private theorem first_zero (F C m j : PTm n) (z : Γ ⊢[PRAAx] zeroColumn C m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F C m) j zero ≐ qzero := by
  have hs := slot_range m j hj
  refine (cell_congr (.eqRefl _) (slot_complement m j hj).eqSymm (.eqRefl zero)).eqTrans
    ((first_cell F C m _ hs).eqTrans ?_)
  ipra_elim z at (slot m j) with [hs] using [zeroColumn]

private theorem dot_zero (F C T m i : PTm n) (z : Γ ⊢[PRAAx] zeroColumn C m) :
    Γ ⊢[PRAAx] scalarDot T (action F C m) m i zero ≐ qzero := by
  unfold scalarDot
  ipra_qsum_zero [hj] with [z] using [subst_action,subst_zeroColumn]
  ipra_scope j sh Δ shifting [F,C,T,m,i]
  exact (scalar_body_at T' (action F' C' m') i' zero j).eqTrans
    ((qmul_congr (.eqRefl _) (first_zero F' C' m' j z hj)).eqTrans (qmul_zero_right _))

/-- A zero column of coefficients kills the product, even for a
reducible modulus. Read the first column of each multiplication map. -/
theorem zero_numerator (F A B C m : PTm n)
    (h : Γ ⊢[PRAAx] same (action F A m) (mul (action F B m) (action F C m) m) m)
    (z : Γ ⊢[PRAAx] zeroColumn C m) : Γ ⊢[PRAAx] zeroColumn A m := by
  unfold zeroColumn
  ipra_enter [hi] with [h,z] using [RationalSquareComposition.subst_same,subst_mul,subst_action,
    subst_zeroColumn]
  ipra_scope i sh Δ shifting [F,A,B,C,m]
  have hs := slot_range m' i hi
  have hm := le_trans (Common.one_le_succ i) hi
  exact (first_cell F' A' m' i hi).eqSymm.eqTrans ((RationalSquareComposition.get h hs hm).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hs hm).eqTrans (dot_zero F' C' _ m' _ z)))

#print axioms equation
#print axioms zero_numerator

end LeanProofs.IPRA.Analysis.RationalMonicQuotient
