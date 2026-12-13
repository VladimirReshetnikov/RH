import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainPaired

/-! Discharge the row condition and label bounds on both sides of
the actual bordering layout, for an arbitrary vector of row weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalBorderingColumns (columnCount heightAt shorterHeight shorter_height_balance)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow subst_rowLabelsBelow row_labels_below_at
  borderColumn borderLayout subst_borderLayout border_column_at border_parent_height border_parent_paired
  columnsLabelRange columnLabelRange columnLabelRangeAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedColumn (F R N j : PTm n) :=
  let m := sndT (entry F j)
  pairedPrefix (fstT (entry F j)) (entry R j) m ⋏ rowLabelsBelow (entry R j) m N
ipra_subst pairedColumn

def pairedLayout (F R d N : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  pairedColumn (Syn.shift F) (Syn.shift R) (Syn.shift N) (var 0))
ipra_subst pairedLayout [Syn.subst_shift,Syn.shift_subst]

theorem paired_at (F R d N j : PTm n) (h : Γ ⊢[PRAAx] pairedLayout F R d N)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] pairedColumn F R N j := by
  ipra_elim h at j with [hj] using [pairedLayout,subst_pairedColumn]

theorem paired_columns (F R d N Z : PTm n) (h : Γ ⊢[PRAAx] pairedLayout F R d N) :
    Γ ⊢[PRAAx] uniformColumns (rowCharges Z N) F d := by
  unfold uniformColumns
  ipra_enter [hi] with [h] using [subst_pairedLayout,subst_rowCharges]
  have c := paired_at _ _ _ _ _ h hi
  exact paired_uniform _ _ _ _ _ c.andE₁ c.andE₂

theorem paired_bounds (F R d N : PTm n) (h : Γ ⊢[PRAAx] pairedLayout F R d N) :
    Γ ⊢[PRAAx] columnsLabelRange F d N := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj,hr,hk] with [h] using [subst_pairedLayout,subst_sndT,subst_fstT,subst_entry]
  have c := paired_at _ _ _ _ _ h hj
  exact lt_congr (paired_prefix_at _ _ _ _ _ c.andE₁ hr hk).eqSymm
    (.eqRefl _) (row_labels_below_at _ _ _ _ _ c.andE₂ hr hk)

theorem shorter_labels (R p w N j : PTm n)
    (h : Γ ⊢[PRAAx] rowLabelsBelow R (heightAt p j) N) :
    Γ ⊢[PRAAx] rowLabelsBelow R (shorterHeight p w j) N := by
  have l := le_congr (Γ := Γ) (.eqRefl _) (shorter_height_balance p w j) (le_add_right _ _)
  unfold rowLabelsBelow SourceCoefficientReductionPivotLayout.rowLabelsBelowAt
  ipra_enter [hr,hk] with [h,l] using [subst_rowLabelsBelow,subst_entry]
  exact row_labels_below_at _ _ _ _ _ h (lt_of_lt_of_le hr l) (lt_of_lt_of_le hk l)

theorem parent_layout (F G R p w u N d : PTm n)
    (h : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] pairedLayout F R d N := by
  unfold pairedLayout
  ipra_enter [hj] with [h,hd] using [subst_borderLayout,TerminalBorderingColumns.subst_columnCount]
  have c := border_column_at _ _ _ _ _ _ _ _ h (lt_of_lt_of_le hj hd)
  unfold pairedColumn
  dsimp only
  ipra_rw [border_parent_height _ _ _ _ _ _ _ _ c] using [subst_pairedPrefix,subst_rowLabelsBelow]
  exact .andI (border_parent_paired _ _ _ _ _ _ _ _ c) c.andE₂.andE₂.andE₂

theorem child_layout (F G R p w u N d : PTm n)
    (h : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] pairedLayout G R d N := by
  unfold pairedLayout
  ipra_enter [hj] with [h,hd] using [subst_borderLayout,TerminalBorderingColumns.subst_columnCount]
  have c := border_column_at _ _ _ _ _ _ _ _ h (lt_of_lt_of_le hj hd)
  unfold pairedColumn
  dsimp only
  ipra_rw [c.andE₂.andE₁] using [subst_pairedPrefix,subst_rowLabelsBelow]
  exact .andI c.andE₂.andE₂.andE₁ (shorter_labels _ _ _ _ _ c.andE₂.andE₂.andE₂)

#print axioms paired_at
#print axioms paired_columns
#print axioms paired_bounds
#print axioms shorter_labels
#print axioms parent_layout
#print axioms child_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
