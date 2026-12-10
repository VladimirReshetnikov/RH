import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicRemainderMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicConvolutionOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal

/-!
# The literal product of monic multiplication matrices

Associate the two finite matrix dots using a grid of original cyclic
coefficients. The increasing matrix index is reversed exactly once so
the inner dot reads the descending vector of the original right stage.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicProductMatrixOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalFiberVandermonde
  (table table_lookup subst_table fields productData field_at subst_fields subst_productData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement stage subst_stage matrix subst_matrix)
open GaussianScalarDeterminant (evaluatedTable subst_evaluatedTable)
open GaussianMonicCyclicBasis (orbit subst_orbit)
open GaussianMonicCompanionAction (column multiplication_matrix_cell)
open GaussianMonicShiftedOrbit (weighted weighted_cell weighted_term_at subst_orbitTable subst_column)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates weighted_restart)
open GaussianMonicConvolutionOrbit (shiftedSum datum subst_datum shifted_term_at)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The existing computed multiplication matrix after specializing its
scalar parameter. -/
def sourceMatrix (F G m a c x : PTm n) : PTm n :=
  evaluatedTable (matrix F G m a c) m x

ipra_subst sourceMatrix [subst_evaluatedTable,subst_matrix]

private def matrixOrbitEntry (F m c x r i k : PTm n) : PTm n :=
  entry (orbit F m c x (k+slot m i)) (slot m r)

ipra_subst matrixOrbitEntry [subst_entry,subst_orbit,subst_slot,PTm.subst_add]

private def matrixOrbitBody : PTm 3 :=
  matrixOrbitEntry (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2)
    (fields (var 2) 3) (fields (var 2) 4) (var 0) (var 1)

private def orbitGrid (F m c x r : PTm n) : PTm n :=
  table matrixOrbitBody m m (productData F m c x r)

ipra_subst orbitGrid [subst_table,subst_productData]

private theorem orbit_grid_at (F m c x r i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    cell (orbitGrid F m c x r) i k ≐ matrixOrbitEntry F m c x r i k := by
  refine (table_lookup matrixOrbitBody m m _ i k hi hk).eqTrans ?_
  simp only [matrixOrbitBody,subst_matrixOrbitEntry,subst_fields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (matrixOrbitEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [field_at F m c x r 0,field_at F m c x r 1,field_at F m c x r 2,field_at F m c x r 3,
      field_at F m c x r 4,.eqRefl i,.eqRefl k]

private def rowBody : PTm 3 := entry (var 2) (var 1)
private def coefficientRow (V m : PTm n) : PTm n := table rowBody one m V

ipra_subst coefficientRow [subst_table]

private theorem coefficient_row_at (V m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (coefficientRow V m) zero i ≐ entry V i := by
  simpa only [coefficientRow,rowBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using table_lookup rowBody one m V zero i (le_refl one) hi

private theorem dot_left_row (F G m a c x r k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    cell (rightMap (coefficientRow (values G m x) m) (orbitGrid F m c x r) one m m) zero k ≐
      cell (sourceMatrix F G m a c x) r k := by
  let P := values G m x
  let A := coefficientRow P m
  let B := orbitGrid F m c x r
  let r₀ := slot m r
  let D := GaussianMonicShiftedOrbit.orbitTable F m c x m k
  have dot : Γ ⊢[PRAAx] scalarDot A B m zero k ≐ scalarDot D (column P m) m r₀ zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [kk := hk, rr := hr] using [P, A, B, D, r₀]
    exact ((scalar_body_at _ _ zero _ (var 0)).eqTrans
      ((qmul_congr (coefficient_row_at _ _ (var 0) hi) (orbit_grid_at _ _ _ _ _ (var 0) _ hi kk)).eqTrans
        (qmul_commutative _ _))).eqTrans
      (weighted_term_at _ _ _ _ _ _ _ (slot _ _) (var 0) (slot_range _ _ rr) hi).eqSymm
  exact (right_map_cell A B one m m zero k (le_refl one) hk).eqTrans
    (dot.eqTrans ((weighted_cell F m c x m k P r₀ (slot_range _ _ hr)).eqSymm.eqTrans
      ((literal_stage_coordinates F G m a c x k r₀ hm hF hG (slot_range _ _ hr)).eqSymm.eqTrans
        (multiplication_matrix_cell F G m a c x r k hr hk).eqSymm)))

private theorem orbit_add_swap (F m c x r i k : PTm n) : Γ ⊢[PRAAx]
    matrixOrbitEntry F m c x r i (slot m k) ≐
      entry (orbit F m c x (slot m i+slot m k)) (slot m r) := by
  unfold matrixOrbitEntry
  ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,add_comm _ _,.eqRefl _]

/-- The original inner dot against a multiplication column starts the
next companion action at the original right stage. -/
theorem dot_right_stage (F H m b c x r i j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (rightMap (orbitGrid F m c x r) (sourceMatrix F H m b c x) m m m) i j ≐
      cell (weighted F m c x m (j+slot m i) (values H m x)) (slot m r) zero := by
  let P := orbitGrid F m c x r
  let Q := sourceMatrix F H m b c x
  let V := values (stage F H m b c j) m x
  let S := scalarData P Q i j
  let D := GaussianMonicShiftedOrbit.orbitTable F m c x m (slot m i)
  have dot : Γ ⊢[PRAAx] sum (reverseBody scalarBody) m (GaussianRationalFiniteSumReversal.data m S) ≐
      scalarDot D (column V m) m (slot m r) zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [kk] with [ii := hi, jj := hj, rr := hr] using
      [P, Q, V, S, D, GaussianRationalFiniteSumReversal.data]
    have ix := slot_range _ (var 0) kk
    exact ((reverse_body_at scalarBody (var 0) _ _).eqTrans
      ((scalar_body_at _ _ _ _ (slot _ (var 0))).eqTrans
        (qmul_congr ((orbit_grid_at _ _ _ _ _ _ (slot _ (var 0)) ii ix).eqTrans (orbit_add_swap _ _ _ _ _ _ (var 0)))
          ((multiplication_matrix_cell _ _ _ _ _ _ (slot _ (var 0)) _ ix jj).eqTrans
            (entry_congr (.eqRefl _) (slot_complement _ (var 0) kk)))))).eqTrans
      (weighted_term_at _ _ _ _ _ _ _ (slot _ _) (var 0) (slot_range _ _ rr) kk).eqSymm
  exact (right_map_cell P Q m m m i j hi hj).eqTrans
    ((sum_reverse scalarBody m S).eqSymm.eqTrans (dot.eqTrans
      ((weighted_cell F m c x m (slot m i) V (slot m r) (slot_range _ _ hr)).eqSymm.eqTrans
        (weighted_restart F H m b c x j (slot m i) (slot m r) hm hF hH (slot_range _ _ hr)))))

private theorem with_full_dimension (F m c x j r W i : PTm n)
    (eq : Γ ⊢[PRAAx] succ (pred m) ≐ m) : Γ ⊢[PRAAx]
    cell (weighted F m c x m (j+slot m i) W) r zero ≐
      cell (weighted F m c x (succ (pred m)) (j+slot (succ (pred m)) i) W) r zero := by
  let k := succ (pred m)
  have shift : Γ ⊢[PRAAx] j+slot m i ≐ j+slot k i :=
    congrAdd (.eqRefl _) (congrMonus eq.eqSymm (.eqRefl _))
  have A : Γ ⊢[PRAAx] GaussianMonicShiftedOrbit.orbitTable F m c x m (j+slot m i) ≐
      GaussianMonicShiftedOrbit.orbitTable F m c x k (j+slot k i) := by
    ipra_congr (GaussianMonicShiftedOrbit.orbitTable (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,eq.eqSymm,shift]
  have B : Γ ⊢[PRAAx] column W m ≐ column W k := by
    ipra_congr (column (var 0) (var 1) : PTm 2) with [.eqRefl W,eq.eqSymm]
  have D : Γ ⊢[PRAAx] weighted F m c x m (j+slot m i) W ≐ weighted F m c x k (j+slot k i) W := by
    unfold weighted
    ipra_congr (rightMap (var 0) (var 1) (var 2) (var 3) one : PTm 4) with [A,B,.eqRefl m,eq.eqSymm]
  exact GaussianScalarColumnSelection.cell_congr D (.eqRefl r) (.eqRefl zero)

/-- The product of the original specialized matrices reads the grouped
orbit sum of the two original polynomials. -/
theorem source_product_shifted_sum (F G H m a b c x r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    scalarDot (sourceMatrix F G m a c x) (sourceMatrix F H m b c x) m r j ≐
      shiftedSum F m c x j (slot m r) (values G m x) (values H m x) (pred m) (pred m) := by
  let V := sourceMatrix F G m a c x
  let W := sourceMatrix F H m b c x
  let A := coefficientRow (values G m x) m
  let B := orbitGrid F m c x r
  let Z := rightMap A B one m m
  let T := rightMap B W m m m
  let p := pred m
  let r₀ := slot m r
  let X := datum F m c x j p r₀ (values G m x) (values H m x) p
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have d : Γ ⊢[PRAAx] succ p ≐ m := (Common.pos_of_one_le hm).eqSymm
  have left : Γ ⊢[PRAAx] scalarDot V W m r j ≐ scalarDot Z W m zero j := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hin] with [mm := hm, ff := hF, gg := hG, rr := hr] using [V, W, Z, A, B, subst_rowShape]
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (dot_left_row _ _ _ _ _ _ _ (var 0) mm ff gg rr hin).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ zero _ (var 0)).eqSymm)
  have right : Γ ⊢[PRAAx] scalarDot A T m zero j ≐ shiftedSum F m c x j r₀ (values G m x) (values H m x) p p := by
    unfold scalarDot shiftedSum
    refine (sum_index_congr (Γ := Γ) scalarBody d.eqSymm (.eqRefl (scalarData A T zero j))).eqTrans ?_
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hin] with [mm := hm, ff := hF, hh := hH, rr := hr, jj := hj] using [A, T, X, B, W, p, r₀, subst_rowShape]
    have dd := (Common.pos_of_one_le mm).eqSymm
    have ii := lt_congr (.eqRefl (var 0)) dd hin
    exact ((scalar_body_at _ _ zero _ (var 0)).eqTrans
      (qmul_congr (coefficient_row_at _ _ (var 0) ii)
        ((dot_right_stage _ _ _ _ _ _ _ (var 0) _ mm ff hh rr ii jj).eqTrans
          (with_full_dimension _ _ _ _ _ (slot _ _) _ (var 0) dd)))).eqTrans
      (shifted_term_at _ _ _ _ _ _ (slot _ _) _ _ _ (var 0)).eqSymm
  exact left.eqTrans ((right_map_cell Z W one m m zero j z hj).eqSymm.eqTrans
    ((right_map_assoc_at A B W one m m m zero j z hj).eqTrans
      ((right_map_cell A T one m m zero j z hj).eqTrans right)))

end LeanProofs.IPRA.Analysis.GaussianMonicProductMatrixOrbit
