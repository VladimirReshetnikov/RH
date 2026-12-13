import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteUniformLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelLayout

/-! Encode the heights of the selected columns as a valid ordinal in the single-colour table. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open MinorSource (repeatSite subst_repeatSite)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalSourceFamilyTable (shape horizon columns rowColours columnColours tableSize
  subst_shape subst_horizon subst_columns subst_rowColours subst_columnColours subst_tableSize)
open TerminalSourceHeightWords (heightWord boundedHeights heightRadix decodedHeights
  height_word_bound height_decode_pack subst_heightWord subst_boundedHeights subst_decodedHeights)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight)
open ReplayLabel (singleColour sameColour subst_singleColour subst_sameColour)
open SourceCoefficientReductionCellDiagram (cellFits cell_inputs_valid cellDiagram cellFibres
  subst_cellDiagram subst_cellFibres)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnBounds (V m b : PTm n) :=
  Fm.all (lt (var 0) (length (Syn.shift V)) ⟶
    le (sndT (entry (Syn.shift V) (var 0))) (Syn.shift m) ⋏
    lt (sndT (entry (Syn.shift V) (var 0))) (Syn.shift b) ⋏
    labelRange (fstT (entry (Syn.shift V) (var 0))) (sndT (entry (Syn.shift V) (var 0))) (Syn.shift b))
ipra_subst columnBounds [Syn.subst_shift,Syn.shift_subst]

theorem column_bounds_at (V m b j : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b)
    (hj : Γ ⊢[PRAAx] lt j (length V)) :
    Γ ⊢[PRAAx] le (sndT (entry V j)) m ⋏ lt (sndT (entry V j)) b ⋏
      labelRange (fstT (entry V j)) (sndT (entry V j)) b := by
  ipra_elim ok at j with [hj] using [columnBounds,subst_length,subst_entry,subst_labelRange]

def fullShape (V m b : PTm n) :=
  shape b (length V) (repeatSite zero m) (repeatSite zero (length V))
ipra_subst fullShape

def heightBody : PTm 2 := sndT (entry (var 1) (var 0))

def columnHeights (V : PTm n) := sequence heightBody (length V) V
ipra_subst columnHeights

def fullLevel (V b : PTm n) := heightWord b (length V) (columnHeights V)
ipra_subst fullLevel

theorem column_height_at (V j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length V)) :
    Γ ⊢[PRAAx] entry (columnHeights V) j ≐ sndT (entry V j) := by
  refine (sequence_decode heightBody hj).eqTrans ?_
  ipra_eval [heightBody,subst_entry]

theorem height_bounds (V m b : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b) :
    Γ ⊢[PRAAx] boundedHeights b (length V) (columnHeights V) := by
  unfold boundedHeights heightRadix
  ipra_enter [hj] with [ok] using [subst_length,subst_columnBounds,subst_columnHeights]
  exact lt_congr (column_height_at _ _ hj).eqSymm (.eqRefl _)
    (Common.succ_le_succ (le_of_lt (column_bounds_at _ _ _ _ ok hj).andE₂.andE₁))

theorem full_extent (V m b : PTm n) :
    Γ ⊢[PRAAx] horizon (fullShape V m b) ≐ b ⋏ columns (fullShape V m b) ≐ length V :=
  .andI (fst_pair _ _).fstE (fst_pair _ _).sndE

theorem full_level_lt (V m b : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b) :
    Γ ⊢[PRAAx] lt (fullLevel V b) (tableSize (fullShape V m b)) := by
  have e := full_extent (Γ := Γ) V m b
  unfold tableSize
  ipra_rw [e.andE₁,e.andE₂] using [TerminalSourceHeightWords.subst_heightSpace]
  exact height_word_bound _ _ _ (height_bounds _ _ _ ok)

#print axioms column_bounds_at
#print axioms column_height_at
#print axioms height_bounds
#print axioms full_extent
#print axioms full_level_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
