import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalHeights

/-! For the computed shape, every fibre has m rows, and the table recovers the original heights. -/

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

theorem repeat_at (s r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (repeatSite s r) i ≐ s := by
  ipra_elim (MinorSource.repeat_belongs s r) at i with [hi] using [MinorSource.belongs,subst_entry]

theorem full_colour (V m b j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length V)) :
    Γ ⊢[PRAAx] sameColour (fullShape V m b) m j := by
  have row : Γ ⊢[PRAAx] rowColours (fullShape V m b) ≐ repeatSite zero m := (snd_pair _ _).fstE
  have col : Γ ⊢[PRAAx] columnColours (fullShape V m b) ≐ repeatSite zero (length V) :=
    (snd_pair _ _).sndE
  unfold sameColour
  ipra_enter [hi] with [hj,row,col] using [subst_rowColours,subst_columnColours,subst_fullShape,
    subst_repeatSite,subst_length]
  exact ((entry_congr row (.eqRefl _)).eqTrans (repeat_at _ _ _ hi)).eqTrans
    ((entry_congr col (.eqRefl _)).eqTrans (repeat_at _ _ _ hj)).eqSymm

theorem full_height (V m b j : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b)
    (hj : Γ ⊢[PRAAx] lt j (length V)) :
    Γ ⊢[PRAAx] tableRowHeight (fullShape V m b) (fullLevel V b) j ≐ sndT (entry V j) := by
  have e := full_extent (Γ := Γ) V m b
  unfold tableRowHeight
  ipra_rw [e.andE₁,e.andE₂] using [subst_entry,subst_decodedHeights]
  exact (height_decode_pack _ _ _ _ (height_bounds _ _ _ ok) hj).eqTrans (column_height_at _ _ hj)

theorem full_single (V m b : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b) :
    Γ ⊢[PRAAx] singleColour (fullShape V m b) m (fullLevel V b) V := by
  unfold singleColour
  ipra_enter [hj] with [ok] using [subst_sameColour,subst_tableRowHeight,subst_fullShape,
    subst_fullLevel,subst_columnBounds,subst_columns]
  ipra_scope j sh Δ shifting [V,m,b]
  have h := lt_congr (.eqRefl _) (full_extent V' m' b').andE₂ hj
  exact .andI (full_colour _ _ _ _ h) (full_height _ _ _ _ ok h)

theorem full_fits (V m b : PTm n) (ok : Γ ⊢[PRAAx] columnBounds V m b) :
    Γ ⊢[PRAAx] cellFits (fullShape V m b) m (fullLevel V b) := by
  unfold cellFits
  ipra_enter [hj] with [ok] using [subst_tableRowHeight,SourceCoefficientReductionFibre.subst_fibreSize,
    subst_fullShape,subst_fullLevel,subst_columnBounds,subst_columns]
  ipra_scope j sh Δ shifting [V,m,b]
  have h := lt_congr (.eqRefl _) (full_extent V' m' b').andE₂ hj
  exact le_congr (full_height _ _ _ _ ok h).eqSymm
    (ReplayLabel.full_size _ _ _ (full_colour _ _ _ _ h)).eqSymm
    (column_bounds_at _ _ _ _ ok h).andE₁

#print axioms repeat_at
#print axioms full_colour
#print axioms full_height
#print axioms full_single
#print axioms full_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
