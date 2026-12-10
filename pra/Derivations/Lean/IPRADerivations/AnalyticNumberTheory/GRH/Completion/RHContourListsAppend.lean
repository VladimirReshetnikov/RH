import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksOffSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinNonvanishing
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution

/-!
# Entry-wise conditions on a concatenation of root lists

Three conditions of the contour pole test are stated for every entry of a list `R` of Gaussian
rationals (the sequences of `Foundations.SequenceComposition`: `length`, `entry`, `append`):

* `ContourCountRoots.offSides J S L U R`: no entry lies on a side line of the rectangle
  `[L/S, 2] × [−U/S, U/S]` (crossing bit zero or strictly interior);
* `ContourCountRoots.capped J S U R H Q`: `H` bounds the height cap and `Q` the scaled denominator
  of every entry;
* `SideMarksOffSides.offRight J R`: no entry has real part exactly `2`.

This module shows that each of them holds for `append R R'` exactly when it holds for `R` and for
`R'`.

* `row_append`, `row_of_append_left`, `row_of_append_right`: the three steps for an arbitrary
  formula `P r` of a point that respects equality of points: an entry of `append a b` below
  `length (append a b)` is an entry of `a` or an entry of `b`, and every entry of `a` and of `b` is
  an entry of `append a b`.
* `off_sides_at`, `capped_at`, `off_right_at`: the three conditions at an arbitrary index term.
* `off_sides_append`, `capped_append`, `off_right_append`: the condition for `append R R'` from
  the conditions for `R` and `R'`.
* `off_sides_of_append`, `capped_of_append`, `off_right_of_append`: the converse, as a
  conjunction.

Every statement holds for arbitrary terms in an arbitrary context. Nothing is assumed beyond the
hypotheses in the signatures (the conditions for the given lists). The module does not prove any of
the three conditions for a particular list.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsAppend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_length append_left append_right append_right_at add_lt_left)
open GaussianRationalL1 (rawDen subst_rawDen)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RetainedRegularSubstitution (subst_strictInterior)
open RetainedPoleStripGeometry (cap)
open ContourCountRoots (offSides capped)
open ContourJoinNonvanishing (subst_offSides)
open SideMarksLines (subst_realPositive subst_realNegative subst_imagPositive subst_imagNegative)
open SideMarksOffSides (offRight)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst RetainedPoleStripGeometry.cap [two]
ipra_subst capped [Syn.subst_shift, Syn.shift_subst]
ipra_subst offRight [neg, one, two, Syn.subst_shift, Syn.shift_subst]

/-! ### An entry-wise formula on a concatenation -/

/-- An entry of a concatenation has every property that all entries of the two parts have. -/
theorem row_append (P : PTm n → Fm PTm n)
    (congr : ∀ (Δ : List (Fm PTm n)) (r r' : PTm n), (Δ ⊢[PRAAx] r ≐ r') → (Δ ⊢[PRAAx] P r) →
      (Δ ⊢[PRAAx] P r'))
    (a b k : PTm n)
    (ha : ∀ j : PTm n, Γ ⊢[PRAAx] lt j (length a) ⟶ P (entry a j))
    (hb : ∀ j : PTm n, Γ ⊢[PRAAx] lt j (length b) ⟶ P (entry b j))
    (hk : Γ ⊢[PRAAx] lt k (length (append a b))) : Γ ⊢[PRAAx] P (entry (append a b) k) := by
  have live : Γ ⊢[PRAAx] lt k (length a+length b) := lt_congr (.eqRefl _) (append_length a b) hk
  refine .orE (lt_or_le k (length a)) ?_ ?_
  · exact congr _ _ _ (append_left (b := b) Prf.hyp0).eqSymm ((ha k).wk.impE Prf.hyp0)
  · have far : le (length a) k :: Γ ⊢[PRAAx] lt (monus k (length a)) (length b) :=
      le_of_add_le_add_right (c := length a)
        (le_congr ((congrSucc (eq_add_of_le
          (Prf.hyp0 : le (length a) k :: Γ ⊢[PRAAx] le (length a) k))).eqTrans (by ipra_ring))
          (add_comm _ _) live.wk)
    exact congr _ _ _ (append_right_at (b := b) Prf.hyp0 live.wk).eqSymm ((hb _).wk.impE far)

/-- An entry of the first part has every property that all entries of the concatenation have. -/
theorem row_of_append_left (P : PTm n → Fm PTm n)
    (congr : ∀ (Δ : List (Fm PTm n)) (r r' : PTm n), (Δ ⊢[PRAAx] r ≐ r') → (Δ ⊢[PRAAx] P r) →
      (Δ ⊢[PRAAx] P r'))
    (a b k : PTm n)
    (h : ∀ j : PTm n, Γ ⊢[PRAAx] lt j (length (append a b)) ⟶ P (entry (append a b) j))
    (hk : Γ ⊢[PRAAx] lt k (length a)) : Γ ⊢[PRAAx] P (entry a k) :=
  congr _ _ _ (append_left (b := b) hk)
    ((h k).impE (lt_of_lt_of_le hk
      (le_congr (.eqRefl _) (append_length a b).eqSymm (le_add_right (length a) (length b)))))

/-- An entry of the second part has every property that all entries of the concatenation have. -/
theorem row_of_append_right (P : PTm n → Fm PTm n)
    (congr : ∀ (Δ : List (Fm PTm n)) (r r' : PTm n), (Δ ⊢[PRAAx] r ≐ r') → (Δ ⊢[PRAAx] P r) →
      (Δ ⊢[PRAAx] P r'))
    (a b k : PTm n)
    (h : ∀ j : PTm n, Γ ⊢[PRAAx] lt j (length (append a b)) ⟶ P (entry (append a b) j))
    (hk : Γ ⊢[PRAAx] lt k (length b)) : Γ ⊢[PRAAx] P (entry b k) :=
  congr _ _ _ (append_right (a := a) hk)
    ((h (length a+k)).impE
      (lt_congr (.eqRefl _) (append_length a b).eqSymm (add_lt_left (length a) hk)))

/-! ### No entry on a side line -/

/-- `offSides` at an index term. -/
theorem off_sides_at (J S L U R k : PTm n) (h : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx] lt k (length R) ⟶
      ((crossingBit J S L U (entry R k) ≐ zero) ⋎ strictInterior J S L U (entry R k)) := by
  ipra_elim h at k using [offSides]

/-- `offSides` under one more variable. -/
theorem off_sides_shift (J S L U R : PTm n) (h : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ.map Fm.shift ⊢[PRAAx] offSides (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
      (Syn.shift R) := by
  simpa only [Syn.shift, Fm.shift, subst_offSides] using h.shift

/-- The condition on one point respects equality of points. -/
theorem off_row_congr (J S L U : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r')
    (h : Δ ⊢[PRAAx] (crossingBit J S L U r ≐ zero) ⋎ strictInterior J S L U r) :
    Δ ⊢[PRAAx] (crossingBit J S L U r' ≐ zero) ⋎ strictInterior J S L U r' := by
  ipra_eqSubst ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (var 0) ≐
    zero) ⋎ strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (var 0))
    using e, h

/-- **No entry of a concatenation lies on a side line, if none of the two parts does.** -/
theorem off_sides_append (J S L U R R' : PTm n) (h : Γ ⊢[PRAAx] offSides J S L U R)
    (h' : Γ ⊢[PRAAx] offSides J S L U R') : Γ ⊢[PRAAx] offSides J S L U (append R R') := by
  have s := off_sides_shift J S L U R h
  have s' := off_sides_shift J S L U R' h'
  unfold offSides
  rw [show Syn.shift (append R R') = append (Syn.shift R) (Syn.shift R') from subst_append _ R R']
  exact .allI (.impI (row_append
    (fun r => (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r ≐ zero) ⋎
      strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r)
    (off_row_congr _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
    (fun j => (off_sides_at _ _ _ _ _ j s).wk) (fun j => (off_sides_at _ _ _ _ _ j s').wk)
    Prf.hyp0))

/-- **No entry of the two parts lies on a side line, if none of the concatenation does.** -/
theorem off_sides_of_append (J S L U R R' : PTm n)
    (h : Γ ⊢[PRAAx] offSides J S L U (append R R')) :
    Γ ⊢[PRAAx] offSides J S L U R ⋏ offSides J S L U R' := by
  have s : Γ.map Fm.shift ⊢[PRAAx] offSides (Syn.shift J) (Syn.shift S) (Syn.shift L)
      (Syn.shift U) (append (Syn.shift R) (Syn.shift R')) := by
    simpa only [Syn.shift, Fm.shift, subst_offSides, subst_append] using h.shift
  refine .andI (.allI (.impI ?_)) (.allI (.impI ?_))
  · exact row_of_append_left
      (fun r => (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r ≐ zero) ⋎
        strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r)
      (off_row_congr _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (off_sides_at _ _ _ _ _ j s).wk) Prf.hyp0
  · exact row_of_append_right
      (fun r => (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r ≐ zero) ⋎
        strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r)
      (off_row_congr _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (off_sides_at _ _ _ _ _ j s).wk) Prf.hyp0

/-! ### The caps -/

/-- `capped` at an index term. -/
theorem capped_at (J S U R H Q k : PTm n) (h : Γ ⊢[PRAAx] capped J S U R H Q) :
    Γ ⊢[PRAAx] lt k (length R) ⟶
      (le (cap J S U (entry R k)) H ⋏ le (S*rawDen (entry R k)) Q) := by
  ipra_elim h at k using [capped]

/-- `capped` under one more variable. -/
theorem capped_shift (J S U R H Q : PTm n) (h : Γ ⊢[PRAAx] capped J S U R H Q) :
    Γ.map Fm.shift ⊢[PRAAx] capped (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R)
      (Syn.shift H) (Syn.shift Q) := by
  simpa only [Syn.shift, Fm.shift, subst_capped] using h.shift

/-- The caps of one point respect equality of points. -/
theorem cap_row_congr (J S U H Q : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r') (h : Δ ⊢[PRAAx] le (cap J S U r) H ⋏ le (S*rawDen r) Q) :
    Δ ⊢[PRAAx] le (cap J S U r') H ⋏ le (S*rawDen r') Q := by
  ipra_eqSubst (le (cap (Syn.shift J) (Syn.shift S) (Syn.shift U) (var 0)) (Syn.shift H) ⋏
    le (Syn.shift S*rawDen (var 0)) (Syn.shift Q)) using e, h

/-- **Caps of the two parts are caps of the concatenation.** -/
theorem capped_append (J S U R R' H Q : PTm n) (h : Γ ⊢[PRAAx] capped J S U R H Q)
    (h' : Γ ⊢[PRAAx] capped J S U R' H Q) : Γ ⊢[PRAAx] capped J S U (append R R') H Q := by
  have s := capped_shift J S U R H Q h
  have s' := capped_shift J S U R' H Q h'
  unfold capped
  rw [show Syn.shift (append R R') = append (Syn.shift R) (Syn.shift R') from subst_append _ R R']
  exact .allI (.impI (row_append
    (fun r => le (cap (Syn.shift J) (Syn.shift S) (Syn.shift U) r) (Syn.shift H) ⋏
      le (Syn.shift S*rawDen r) (Syn.shift Q))
    (cap_row_congr _ _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
    (fun j => (capped_at _ _ _ _ _ _ j s).wk) (fun j => (capped_at _ _ _ _ _ _ j s').wk)
    Prf.hyp0))

/-- **Caps of the concatenation are caps of the two parts.** -/
theorem capped_of_append (J S U R R' H Q : PTm n)
    (h : Γ ⊢[PRAAx] capped J S U (append R R') H Q) :
    Γ ⊢[PRAAx] capped J S U R H Q ⋏ capped J S U R' H Q := by
  have s : Γ.map Fm.shift ⊢[PRAAx] capped (Syn.shift J) (Syn.shift S) (Syn.shift U)
      (append (Syn.shift R) (Syn.shift R')) (Syn.shift H) (Syn.shift Q) := by
    simpa only [Syn.shift, Fm.shift, subst_capped, subst_append] using h.shift
  refine .andI (.allI (.impI ?_)) (.allI (.impI ?_))
  · exact row_of_append_left
      (fun r => le (cap (Syn.shift J) (Syn.shift S) (Syn.shift U) r) (Syn.shift H) ⋏
        le (Syn.shift S*rawDen r) (Syn.shift Q))
      (cap_row_congr _ _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (capped_at _ _ _ _ _ _ j s).wk) Prf.hyp0
  · exact row_of_append_right
      (fun r => le (cap (Syn.shift J) (Syn.shift S) (Syn.shift U) r) (Syn.shift H) ⋏
        le (Syn.shift S*rawDen r) (Syn.shift Q))
      (cap_row_congr _ _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (capped_at _ _ _ _ _ _ j s).wk) Prf.hyp0

/-! ### No entry on the right side -/

/-- `offRight` at an index term. -/
theorem off_right_at (J R k : PTm n) (h : Γ ⊢[PRAAx] offRight J R) :
    Γ ⊢[PRAAx] lt k (length R) ⟶
      neg (realPositive J (entry R k) ≐ two*rawDen (entry R k)+realNegative (entry R k)) := by
  ipra_elim h at k using [offRight, neg, one, two]

/-- `offRight` under one more variable. -/
theorem off_right_shift (J R : PTm n) (h : Γ ⊢[PRAAx] offRight J R) :
    Γ.map Fm.shift ⊢[PRAAx] offRight (Syn.shift J) (Syn.shift R) := by
  simpa only [Syn.shift, Fm.shift, subst_offRight] using h.shift

/-- The condition on one point respects equality of points. -/
theorem right_row_congr (J : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r')
    (h : Δ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r)) :
    Δ ⊢[PRAAx] neg (realPositive J r' ≐ two*rawDen r'+realNegative r') := by
  ipra_eqSubst (neg (realPositive (Syn.shift J) (var 0) ≐
    two*rawDen (var 0)+realNegative (var 0))) using e, h [neg, one, two]

/-- **No entry of a concatenation has real part `2`, if none of the two parts has.** -/
theorem off_right_append (J R R' : PTm n) (h : Γ ⊢[PRAAx] offRight J R)
    (h' : Γ ⊢[PRAAx] offRight J R') : Γ ⊢[PRAAx] offRight J (append R R') := by
  have s := off_right_shift J R h
  have s' := off_right_shift J R' h'
  unfold offRight
  rw [show Syn.shift (append R R') = append (Syn.shift R) (Syn.shift R') from subst_append _ R R']
  exact .allI (.impI (row_append
    (fun r => neg (realPositive (Syn.shift J) r ≐ two*rawDen r+realNegative r))
    (right_row_congr _) (Syn.shift R) (Syn.shift R') (var 0)
    (fun j => (off_right_at _ _ j s).wk) (fun j => (off_right_at _ _ j s').wk) Prf.hyp0))

/-- **No entry of the two parts has real part `2`, if none of the concatenation has.** -/
theorem off_right_of_append (J R R' : PTm n) (h : Γ ⊢[PRAAx] offRight J (append R R')) :
    Γ ⊢[PRAAx] offRight J R ⋏ offRight J R' := by
  have s : Γ.map Fm.shift ⊢[PRAAx] offRight (Syn.shift J)
      (append (Syn.shift R) (Syn.shift R')) := by
    simpa only [Syn.shift, Fm.shift, subst_offRight, subst_append] using h.shift
  refine .andI (.allI (.impI ?_)) (.allI (.impI ?_))
  · exact row_of_append_left
      (fun r => neg (realPositive (Syn.shift J) r ≐ two*rawDen r+realNegative r))
      (right_row_congr _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (off_right_at _ _ j s).wk) Prf.hyp0
  · exact row_of_append_right
      (fun r => neg (realPositive (Syn.shift J) r ≐ two*rawDen r+realNegative r))
      (right_row_congr _) (Syn.shift R) (Syn.shift R') (var 0)
      (fun j => (off_right_at _ _ j s).wk) Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsAppend
