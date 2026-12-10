import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder

/-!
# `factorsApart` of concatenated lists

`TubeMarksNodes.factorsApart R z e F`: every entry of the list `R` is at distance at least `e/F`
from `z`.

## Results (arbitrary terms, arbitrary context)

* `apart_congr`, `apart_mono`: `factorsApart` respects a derived equation of the lists and is
  monotone in the distance (`e′/F′ ≤ e/F`, cleared: `e′·F ≤ e·F′`);
* `apart_append`: `factorsApart` of two lists gives `factorsApart` of their concatenation
  (`Foundations.SequenceComposition.append`);
* `blocksApart inner outer x N z e F`: every block `o < N` of a concatenated family is away from
  `z`; `fold_entry_apart`, `fold_apart`: **`blocksApart` gives `factorsApart` of the fold**
  (`Foundations.SequenceComposition.fold`), by bounded induction on the number of blocks for one
  fixed index of the list (the statement for one index is quantifier-free).

Not proved here: nothing is said about any particular list.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaLists

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append fold subst_fold
  fold_zero fold_succ block subst_block empty_length append_length append_left append_right_at
  offset_lt entry_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open JoinNoGoOrder (lower_mono)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Lists -/

/-- `factorsApart` respects a derived equation of the lists. -/
theorem apart_congr {R R' : PTm n} (z e F : PTm n) (hR : Γ ⊢[PRAAx] R ≐ R')
    (far : Γ ⊢[PRAAx] factorsApart R z e F) : Γ ⊢[PRAAx] factorsApart R' z e F := by
  ipra_enter [hi] with [hR]
  have hi' := lt_congr (.eqRefl _) (congrFst hR).eqSymm hi
  exact lower_congr (qsub_congr (.eqRefl _) (entry_congr hR (.eqRefl _))) (.eqRefl _) (.eqRefl _)
    (far.allOpen.wk.impE hi')

/-- `factorsApart` is monotone in the distance: `e′/F′ ≤ e/F`. -/
theorem apart_mono (R z e F e' F' : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hF' : Γ ⊢[PRAAx] le one F') (h : Γ ⊢[PRAAx] le (e'*F) (e*F'))
    (far : Γ ⊢[PRAAx] factorsApart R z e F) : Γ ⊢[PRAAx] factorsApart R z e' F' := by
  ipra_enter [hi] with [hF, hF', h]
  exact lower_mono _ _ _ _ _ hF hF' (far.allOpen.wk.impE hi) h

/-- **`factorsApart` of a concatenation.** -/
theorem apart_append (A B z e F : PTm n) (hA : Γ ⊢[PRAAx] factorsApart A z e F)
    (hB : Γ ⊢[PRAAx] factorsApart B z e F) : Γ ⊢[PRAAx] factorsApart (append A B) z e F := by
  ipra_enter [hi] with [hA, hB] using [subst_append]
  have hi' := lt_congr (.eqRefl _) (append_length _ _) hi
  refine .orE (lt_or_le (var 0) (length (Syn.shift A))) ?_ ?_
  · exact lower_congr (qsub_congr (.eqRefl _) (append_left Prf.hyp0).eqSymm) (.eqRefl _)
      (.eqRefl _) (factor_at _ _ _ _ (var 0) hA.wk Prf.hyp0)
  · exact lower_congr (qsub_congr (.eqRefl _) (append_right_at Prf.hyp0 hi'.wk).eqSymm)
      (.eqRefl _) (.eqRefl _)
      (factor_at _ _ _ _ _ hB.wk (offset_lt Prf.hyp0 hi'.wk))

/-! ### A concatenated family -/

/-- Every block `o < N` of the family is away from `z`. -/
def blocksApart (inner : PR 2) (outer x N z e F : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    factorsApart (block inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z)
      (Syn.shift e) (Syn.shift F))
ipra_subst blocksApart [Syn.subst_shift, Syn.shift_subst]

/-- One entry of the concatenation of the first `N` blocks. -/
theorem fold_entry_apart (inner : PR 2) (outer x N z e F i : PTm n)
    (blocks : Γ ⊢[PRAAx] blocksApart inner outer x N z e F)
    (hi : Γ ⊢[PRAAx] lt i (length (fold inner outer x N))) :
    Γ ⊢[PRAAx] lower (qsub z (entry (fold inner outer x N) i)) e F := by
  refine Prf.impE ?_ hi
  ipra_qfind_upto N with
    (lt (Syn.shift i) (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0))) ⟶
      lower (qsub (Syn.shift z)
        (entry (fold inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift i)))
        (Syn.shift e) (Syn.shift F))
    (⟨lt_QF _ _, le_QF _ _⟩)
  · exact .impI (lt_zero_absurd _
      (lt_congr (.eqRefl _) ((congrFst (fold_zero inner outer x)).eqTrans empty_length)
        Prf.hyp0))
  · ipra_step [ih, hlt]
    ipra_enter [hi1] with [ih, hlt]
    have hi' := lt_congr (.eqRefl _)
      ((congrFst (fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0))).eqTrans
        (append_length _ _)) hi1
    have bl := (blocks.allOpen.wk.wk.wk).impE hlt
    refine .orE (lt_or_le (Syn.shift i)
      (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0)))) ?_ ?_
    · exact lower_congr
        (qsub_congr (.eqRefl _)
          ((entry_congr (fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0))
            (.eqRefl _)).eqTrans (append_left Prf.hyp0)).eqSymm)
        (.eqRefl _) (.eqRefl _) (ih.wk.impE Prf.hyp0)
    · exact lower_congr
        (qsub_congr (.eqRefl _)
          ((entry_congr (fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0))
            (.eqRefl _)).eqTrans (append_right_at Prf.hyp0 hi'.wk)).eqSymm)
        (.eqRefl _) (.eqRefl _)
        (factor_at _ _ _ _ _ bl.wk (offset_lt Prf.hyp0 hi'.wk))

/-- **`factorsApart` of a concatenated family from `factorsApart` of its blocks.** -/
theorem fold_apart (inner : PR 2) (outer x N z e F : PTm n)
    (blocks : Γ ⊢[PRAAx] blocksApart inner outer x N z e F) :
    Γ ⊢[PRAAx] factorsApart (fold inner outer x N) z e F := by
  ipra_enter [hi] with [blocks] using [subst_fold]
  exact fold_entry_apart inner _ _ _ _ _ _ (var 0) blocks hi

#print axioms apart_congr
#print axioms apart_mono
#print axioms apart_append
#print axioms fold_entry_apart
#print axioms fold_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaLists
