import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowFrameSupport
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRightInverse

/-!
# Reading the restricted matrix in a completed frame

The first coordinates of a completed frame must read the same
linear map as the original numerical subspace. The equality below
identifies the actual table codes before taking terminal minors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSubspaceSupport

open_ipra exports
open TerminalRowCoordinateSupport
  (coordinateTable subst_coordinateTable coordinate_at coordinateRow subst_coordinateRow coordinate_row_at
    ambientOmegaProduct ambientWeightB ambientData subst_ambientData)
open TerminalRowFrameSupport (ambient_product_le_framed_support)
open TerminalRowExtensionBound (selectionData)
open TerminalRowSpanWeight (validityData)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank rank_bound)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalRowFrame
  (frame subst_frame frame_original_cell frame_square_shape frame_rank)
open LeanProofs.IPRA.Analysis.GaussianRationalTransposeRightInverse
  (transposeRightInverse transpose_right_inverse_identity)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank
  (rightMap subst_rightMap right_map_row_at right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarDot scalar_body_at subst_scalarData)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table row)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (rowCombination subst_rowCombination)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr sequence_congr_bounded)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sameRowPrefix (T U i N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift T) (Syn.shift i) (var 0) ≐ cell (Syn.shift U) (Syn.shift i) (var 0))

ipra_subst sameRowPrefix [subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- The first `N` columns of the two presentations read the same cells. -/
def sameColumnPrefix (T U V N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift V) ⟶ sameRowPrefix (Syn.shift T) (Syn.shift U) (var 0) (Syn.shift N))

ipra_subst sameColumnPrefix [subst_sameRowPrefix, Syn.subst_shift, Syn.shift_subst]

/-- Read one cell of the common column prefix. -/
theorem same_column_prefix_at {T U V N i j : PTm n}
    (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N)
    (hi : Γ ⊢[PRAAx] lt i V) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell T i j ≐ cell U i j :=
  .impE (by simpa only [sameRowPrefix, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using
    (.impE (by simpa only [sameColumnPrefix, Fm.subst_imp, subst_lt, subst_sameRowPrefix, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE i) hi : Γ ⊢[PRAAx] sameRowPrefix T U i N).allE j) hj

private theorem prefix_dot_eq (B : PTm n) {T U V N i j : PTm n}
    (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scalarDot B T V i j ≐ scalarDot B U V i j := by
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift V) :: Γ.map Fm.shift
  have prefixProof : Γ.map Fm.shift ⊢[PRAAx] sameColumnPrefix (Syn.shift T) (Syn.shift U) (Syn.shift V) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_sameColumnPrefix] using h.shift
  simpa only [Δ, Syn.shift, subst_scalarData] using
    (scalar_body_at (Γ := Δ) (Syn.shift B) (Syn.shift T) (Syn.shift i) (Syn.shift j) (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (same_column_prefix_at (Γ := Δ) prefixProof.wk Prf.hyp0 (Order.shift_lt hj).wk)).eqTrans
        (scalar_body_at (Syn.shift B) (Syn.shift U) (Syn.shift i) (Syn.shift j) (var 0)).eqSymm)

theorem generated_sequence_eq (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (sequence f N x)) (var 0) ≐ entry (Syn.shift (sequence g N y)) (var 0))) :
    Γ ⊢[PRAAx] sequence f N x ≐ sequence g N y := by
  refine sequence_congr_bounded f g N x y (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have same : Δ ⊢[PRAAx] entry (sequence f (Syn.shift N) (Syn.shift x)) (var 0) ≐
      entry (sequence g (Syn.shift N) (Syn.shift y)) (var 0) := by
    simpa only [Δ, Syn.shift, subst_sequence] using Prf.impE h.allOpen.wk Prf.hyp0
  exact (sequence_decode f (x := Syn.shift x) Prf.hyp0).eqSymm.eqTrans
    (same.eqTrans (sequence_decode g (x := Syn.shift y) Prf.hyp0))

private theorem mapped_prefix_cell (B T U b V N i j : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (coordinateTable (rightMap B T b V V) b N) i j ≐ cell (rightMap B U b V N) i j :=
  (coordinate_at (rightMap B T b V V) b N hi hj).eqTrans
    ((right_map_cell B T b V V i j hi (lt_of_lt_of_le hj hNV)).eqTrans
      ((prefix_dot_eq B h hj).eqTrans (right_map_cell B U b V N i j hi hj).eqSymm))

private theorem coordinate_map_row (B T U b V N i : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N)
    (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] coordinateRow (rightMap B T b V V) i N ≐ rowCombination U V N (entry B i) := by
  unfold coordinateRow row rowCombination
  refine generated_sequence_eq _ _ N _ _ (.allI (.impI ?_))
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  have prefix' : Γ.map Fm.shift ⊢[PRAAx] sameColumnPrefix (sh T) (sh U) (sh V) (sh N) := by
    simpa only [Fm.shift, Syn.shift, subst_sameColumnPrefix, sh] using h.shift
  have len : Δ ⊢[PRAAx] lt (sh i) (sh b) := (Order.shift_lt hi).wk
  change Δ ⊢[PRAAx] entry (Syn.shift (coordinateRow (rightMap B T b V V) i N)) (var 0) ≐
    entry (Syn.shift (rowCombination U V N (entry B i))) (var 0)
  simpa only [Δ, sh, Syn.shift, subst_coordinateRow, subst_rightMap, subst_rowCombination, subst_entry] using
    (entry_congr (coordinate_row_at (rightMap (sh B) (sh T) (sh b) (sh V) (sh V)) (sh b) (sh N) (sh i) len)
      (.eqRefl (var 0))).eqSymm.eqTrans
      ((mapped_prefix_cell (sh B) (sh T) (sh U) (sh b) (sh V) (sh N) (sh i) (var 0)
        (Order.shift_le hNV).wk prefix'.wk len Prf.hyp0).eqTrans
        (entry_congr (right_map_row_at (sh B) (sh U) (sh b) (sh V) (sh N) (sh i) len) (.eqRefl (var 0))))

/-- Restricting the mapped frame reads exactly the table computed by the original restricted map. -/
theorem coordinate_right_map_eq (B T U b V N : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N) :
    Γ ⊢[PRAAx] coordinateTable (rightMap B T b V V) b N ≐ rightMap B U b V N := by
  unfold coordinateTable table rightMap
  refine generated_sequence_eq _ _ b _ _ (.allI (.impI ?_))
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh b) :: Γ.map Fm.shift
  have prefix' : Γ.map Fm.shift ⊢[PRAAx] sameColumnPrefix (sh T) (sh U) (sh V) (sh N) := by
    simpa only [Fm.shift, Syn.shift, subst_sameColumnPrefix, sh] using h.shift
  change Δ ⊢[PRAAx] entry (Syn.shift (coordinateTable (rightMap B T b V V) b N)) (var 0) ≐
    entry (Syn.shift (rightMap B U b V N)) (var 0)
  simpa only [Δ, sh, Syn.shift, subst_coordinateTable, subst_rightMap] using
    (coordinate_row_at (rightMap (sh B) (sh T) (sh b) (sh V) (sh V)) (sh b) (sh N) (var 0) Prf.hyp0).eqTrans
      ((coordinate_map_row (sh B) (sh T) (sh U) (sh b) (sh V) (sh N) (var 0)
        (Order.shift_le hNV).wk prefix'.wk Prf.hyp0).eqTrans
        (right_map_row_at (sh B) (sh U) (sh b) (sh V) (sh N) (var 0) Prf.hyp0).eqSymm)

/-- Transposing the completed row frame preserves the actual subspace columns. -/
theorem completed_frame_prefix (W N V : PTm n)
    (hLen : Γ ⊢[PRAAx] length W ≐ N) (hNV : Γ ⊢[PRAAx] le N V) :
    Γ ⊢[PRAAx] sameColumnPrefix (transpose (frame W N V) V V) (transpose W N V) V N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) (sh N) :: List.map Fm.shift (lt (var 0) (Syn.shift V) :: Γ.map Fm.shift)
  have rowBound : Δ ⊢[PRAAx] lt (var 1) (sh V) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift V) Prf.hyp0).wk
  have len : Δ ⊢[PRAAx] length (sh W) ≐ sh N := by
    simpa only [Δ, sh, List.map_cons, Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hLen.shift.shift.wk.wk
  simpa only [Δ, sh, Syn.shift, subst_transpose, subst_frame, Syn.subst_var, Fin.succ_zero_eq_one] using
    (transpose_lookup (frame (sh W) (sh N) (sh V)) (sh V) (sh V) (var 1) (var 0) rowBound
      (lt_of_lt_of_le Prf.hyp0 (Order.shift_le (Order.shift_le hNV).wk).wk)).eqTrans
      ((frame_original_cell (sh W) (sh N) (sh V) (var 0) (var 1) len Prf.hyp0).eqTrans
        (transpose_lookup (sh W) (sh N) (sh V) (var 1) (var 0) rowBound Prf.hyp0).eqSymm)

/-- The weighted minor support in a subspace presentation with its ambient row data. -/
def weightedMinorSupport (w : PTm 2) (A C b V N x : PTm n) : PTm n :=
  ap2 (sumF (minorSupportWeightB (ambientWeightB w))) (pw b N)
    (pairT A (selectionData b N (validityData A b N (ambientData C V x))))

ipra_subst weightedMinorSupport [subst_ap2, pw, validityData, selectionData, subst_pairT, subst_ambientData]

/-- The original ambient cuts bound the actual restricted minors for every full-rank numerical subspace. -/
theorem ambient_product_le_subspace_support (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (ambientOmegaProduct w B b V N x)
      (factorial N * weightedMinorSupport w (rightMap B (transpose W N V) b V N)
        (rightMap B (transpose (frame W N V) V V) b V V) b V N x) := by
  let F := frame W N V; let T := transpose F V V
  let C := rightMap B T b V V; let A := rightMap B (transpose W N V) b V N
  have hNV := le_congr hRank (.eqRefl V) (rank_bound W N V)
  have support : Γ ⊢[PRAAx] weightedMinorSupport w (coordinateTable C b N) C b V N x ≐
      weightedMinorSupport w A C b V N x := by
    ipra_congr (weightedMinorSupport w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [coordinate_right_map_eq B T (transpose W N V) b V N hNV (completed_frame_prefix W N V hW.andE₁ hNV),
        .eqRefl C, .eqRefl b, .eqRefl V, .eqRefl N, .eqRefl x]
      using [subst_weightedMinorSupport, A, C]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) support)
    (ambient_product_le_framed_support w B T (transposeRightInverse F V) b V N x hB hNV hb
      (transpose_right_inverse_identity F V (frame_square_shape W N V hW hRank) (frame_rank W N V hW hRank)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSubspaceSupport
