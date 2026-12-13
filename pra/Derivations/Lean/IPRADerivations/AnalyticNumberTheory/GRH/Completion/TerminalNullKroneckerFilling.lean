import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMonomial

/-! A coloured filling uses one direction block. The size of this block
depends on the row count and the height bound, independently of the
number of boxes. The row selector is the stored global row list. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingSelectedLabel (paired_prefix_at)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt)
open SourceCoefficientReductionSemiFillingSplits (colouredFilling coloured_column_at)
open SourceCoefficientReductionSemiMinor (colour_rows_at)
open SourceCoefficientReductionUniqueMonomial (heightsWithin heights_within_at)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coloured_direction_lt (F R C K m N d j a k : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling F R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin F d N) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j))) (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry F j)) a k) (directionStride m N) := by
  have col := coloured_column_at F R C K m d j colour hj
  have row := (colour_rows_at _ _ _ _ _ a col.andE₂ ha).andE₁
  exact lt_congr (paired_prefix_at _ _ _ a k col.andE₁ ha hk).eqSymm (.eqRefl _)
    (direction_pair_lt m N _ k row (lt_of_lt_of_le hk (heights_within_at F d N j heights hj)))

theorem coloured_direction_labels (F R C K m N d : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling F R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin F d N) :
    Γ ⊢[PRAAx] columnsLabelRange F d (directionStride m N) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj,ha,hk] with [colour,heights] using [subst_directionStride]
  exact coloured_direction_lt _ _ _ _ _ _ _ (var 2) (var 1) (var 0) colour heights hj ha hk

theorem coloured_direction_cell (p J b D F R C K m N d j a k : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling F R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin F d N) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j))) (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) :
    Γ ⊢[PRAAx] cell (kroneckerRows p J b D m N zero) k (entry (entry R j) a) ≐
      coordinateVector D (kroneckerWeight p J b (cell (fstT (entry F j)) a k)) := by
  have col := coloured_column_at F R C K m d j colour hj
  have row := (colour_rows_at _ _ _ _ _ a col.andE₂ ha).andE₁
  ipra_rw [paired_prefix_at _ _ _ a k col.andE₁ ha hk] using [subst_coordinateVector,subst_kroneckerWeight]
  exact kronecker_first p J b D m N _ k row (lt_of_lt_of_le hk (heights_within_at F d N j heights hj))

theorem coloured_network_cell (p J b D F R C K m N Q s d j a k : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling F R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin F d N) (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j))) (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) :
    Γ ⊢[PRAAx] cell (entry (kroneckerNetwork p J b D m N Q) s) k (entry (entry R j) a) ≐
      coordinateVector D (kroneckerWeight p J b (s * directionStride m N + cell (fstT (entry F j)) a k)) := by
  have col := coloured_column_at F R C K m d j colour hj
  have row := (colour_rows_at _ _ _ _ _ a col.andE₂ ha).andE₁
  ipra_rw [paired_prefix_at _ _ _ a k col.andE₁ ha hk] using [subst_coordinateVector,subst_kroneckerWeight]
  exact kronecker_network_at p J b D m N Q s _ k hs row
    (lt_of_lt_of_le hk (heights_within_at F d N j heights hj))

#print axioms coloured_direction_lt
#print axioms coloured_direction_labels
#print axioms coloured_direction_cell
#print axioms coloured_network_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
