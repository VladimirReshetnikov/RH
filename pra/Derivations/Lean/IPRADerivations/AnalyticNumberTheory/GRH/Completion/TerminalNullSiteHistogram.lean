import IPRADerivations.Foundations.HistogramExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalDegree
import IPRADerivations.Foundations.RuntimePermutationWords

/-! # Actual selectors with any specified histogram

For each site, expand the multiplicities into a list of heights.
A column of height h takes its first h rows, labelled from 0 to h−1.
Use the height cutoff as row capacity and label bound. This gives
a canonical record stack with the prescribed total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity subst_identity identity_lookup)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry apply_entry_at map_at)
open LeanProofs.IPRA.Foundations.HistogramExpansion
  (expand subst_expand expand_count expand_lt overList test_at)
open MinorBudget (counts multiplicity subst_multiplicity multiplicity_at)
open MinorSource (records)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalNullChoice.Stage (table level baseShift boxOffset)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tag : PTm 2 := pairT (identity (var 0)) (var 0)

def selectorList (K N : PTm n) :=
  sequence (applyEntry tag) (length (expand K N)) (pairT (expand K N) zero)
ipra_subst selectorList [subst_expand,subst_length,subst_sequence]

theorem selector_length (K N : PTm n) :
    Γ ⊢[PRAAx] length (selectorList K N) ≐ length (expand K N) :=
  sequence_length _ _ _

theorem selector_at (K N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (expand K N))) :
    let h := entry (expand K N) i
    Γ ⊢[PRAAx] entry (selectorList K N) i ≐ pairT (identity h) h := by
  dsimp only
  refine (map_at tag (expand K N) zero i _ hi).eqTrans ?_
  ipra_eval [tag,subst_identity]

theorem selector_count (K N h : PTm n) (hh : Γ ⊢[PRAAx] lt h N) :
    let V := selectorList K N
    Γ ⊢[PRAAx] multiplicity V (length V) h ≐ entry K h := by
  dsimp only
  ipra_rw [selector_length] using [subst_multiplicity]
  refine Prf.eqTrans ?_ (expand_count K N h hh)
  unfold MinorBudget.multiplicity overList
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_selectorList,subst_expand,subst_length]
  ipra_rw [multiplicity_at,selector_at _ _ _ hi,snd_pair,apply_entry_at,test_at]

private theorem initial_range (h N : PTm n) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] labelRange (identity h) h N := by
  unfold labelRange
  ipra_enter [hi] with [hh] using [subst_identity]
  exact lt_congr (identity_lookup _ _ hi).eqSymm (.eqRefl _) (lt_of_lt_of_le hi (le_of_lt hh))

theorem selector_bounds (K N : PTm n) :
    Γ ⊢[PRAAx] columnBounds (selectorList K N) N N := by
  unfold columnBounds
  ipra_enter [hi] using [subst_selectorList,subst_labelRange,subst_length,subst_entry]
  ipra_scope i sh Δ shifting [K,N]
  have fit := lt_congr (.eqRefl i) (selector_length K' N') hi
  have bound := expand_lt K' N' i fit
  have data := selector_at K' N' i fit
  have ht := (congrSnd data).eqTrans (snd_pair _ _)
  have ltN := lt_congr ht.eqSymm (.eqRefl _) bound
  refine .andI (le_of_lt ltN) (.andI ltN ?_)
  ipra_rw [(congrFst data).eqTrans (fst_pair _ _),ht] using [subst_labelRange]
  exact initial_range _ _ bound

private def selectBody : PTm 2 :=
  selectorList (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def selectors (K Q N : PTm n) := sequence selectBody Q (pairT K N)
ipra_subst selectors [subst_sequence]

theorem selectors_at (K Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (selectors K Q N) s ≐ selectorList (entry K s) N := by
  refine (sequence_decode selectBody hs).eqTrans ?_
  ipra_eval [selectBody,subst_selectorList,subst_entry]

theorem selector_rows (K Q N : PTm n) :
    let V := selectors K Q N
    Γ ⊢[PRAAx] tableBounds V N Q N ⋏ exactCounts V K Q N := by
  dsimp only
  refine .andI ?_ ?_
  · unfold tableBounds
    ipra_enter [hs] using [subst_selectors,subst_columnBounds]
    ipra_rw [selectors_at _ _ _ _ hs] using [subst_columnBounds]
    exact selector_bounds _ _
  · unfold exactCounts
    ipra_enter [hs] using [subst_selectors,subst_exactRow]
    ipra_rw [selectors_at _ _ _ _ hs] using [subst_exactRow]
    unfold exactRow
    ipra_enter [hh] using [subst_selectorList,subst_length,subst_multiplicity,subst_entry]
    exact selector_count _ _ _ hh

theorem selected_stage_counts (A W m h j g Q : PTm n) :
    let N := level m h j
    let K := table A W m h j g Q
    let V := selectors K Q N
    Γ ⊢[PRAAx] counts (fullRecords V N Q N) V Q N ≐ K := by
  intro N K V
  exact stage_counts_code A W m h j g V N Q N (selector_rows K Q N).andE₂

theorem selected_stage_degree (A W m h j g Q G C : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) :
    let N := level m h j
    let K := table A W m h j g Q
    let V := selectors K Q N
    let D := fullRecords V N Q N
    Γ ⊢[PRAAx] MinorSource.degree (records D (fullLabels N Q) V G C N Q N) D Q ≐
      boxTotal A W m (boxOffset m h j g) Q := by
  intro N K V D
  have data := selector_rows (Γ := Γ) K Q N
  exact full_stage_degree A W m h j g V G C N Q N hm hh room (le_refl _) data.andE₁ data.andE₂

#print axioms selector_length
#print axioms selector_at
#print axioms selector_count
#print axioms selector_bounds
#print axioms selectors_at
#print axioms selector_rows
#print axioms selected_stage_counts
#print axioms selected_stage_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
