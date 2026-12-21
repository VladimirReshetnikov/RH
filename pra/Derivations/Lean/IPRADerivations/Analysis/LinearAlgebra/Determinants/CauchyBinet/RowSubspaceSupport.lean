import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode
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
open LeanProofs.IPRA.Analysis.GaussianRightMapCode (right_map_restrict)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList sameCells_at coordinate_eq_iff)
open TerminalRowCoordinateSupport
  (coordinateTable ambientOmegaProduct ambientWeightB ambientData
   subst_ambientData)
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
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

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

private theorem prefix_eq {T U V N : PTm n} : sameColumnPrefix T U V N = sameCells T U V N := by
  simp only [sameColumnPrefix, sameRowPrefix, sameCells, sameList, cell, Syn.shift, subst_entry]

theorem same_column_prefix_at {T U V N i j : PTm n}
    (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N)
    (hi : Γ ⊢[PRAAx] lt i V) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell T i j ≐ cell U i j := by
  rw [prefix_eq] at h
  exact sameCells_at h hi hj

theorem generated_sequence_eq (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (sequence f N x)) (var 0) ≐ entry (Syn.shift (sequence g N y)) (var 0))) :
    Γ ⊢[PRAAx] sequence f N x ≐ sequence g N y :=
  LeanProofs.IPRA.Foundations.SequenceComposition.sequence_eq_of_entries f g N x y h

/-- Restricting the mapped frame reads exactly the table computed by the original restricted map. -/
theorem coordinate_right_map_eq (B T U b V N : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (h : Γ ⊢[PRAAx] sameColumnPrefix T U V N) :
    Γ ⊢[PRAAx] coordinateTable (rightMap B T b V V) b N ≐ rightMap B U b V N := by
  rw [prefix_eq] at h
  exact right_map_restrict (le_refl b) hNV ((coordinate_eq_iff B B b V).iffMp (.eqRefl _)) h

/-- Transposing the completed row frame preserves the actual subspace columns. -/
theorem completed_frame_prefix (W N V : PTm n)
    (hLen : Γ ⊢[PRAAx] length W ≐ N) (hNV : Γ ⊢[PRAAx] le N V) :
    Γ ⊢[PRAAx] sameColumnPrefix (transpose (frame W N V) V V) (transpose W N V) V N := by
  unfold sameColumnPrefix sameRowPrefix
  ipra_enter [hi,hj] with [hLen,hNV] using [subst_transpose,subst_frame,subst_length]
  exact (transpose_lookup _ _ _ _ _ hi (lt_of_lt_of_le hj hNV)).eqTrans
    ((frame_original_cell _ _ _ _ _ hLen hj).eqTrans (transpose_lookup _ _ _ _ _ hi hj).eqSymm)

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
