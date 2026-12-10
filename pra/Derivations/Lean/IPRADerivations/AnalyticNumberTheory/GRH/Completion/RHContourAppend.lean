import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCount

/-!
# The crossing count of a concatenation of root lists

`RetainedRectangleRootSelection.crossingCount J S L U R` is the number of entries of the list `R`
in the closed rectangle with real part between `L/S` and `2` and imaginary part between `−U/S` and
`U/S` in the chart anchored at `J`: the bounded sum of the crossing bits of the entries. Lists are
the sequences of `Foundations.SequenceComposition` (`length`, `entry`, `append`).

* `partial_count_congr`: the partial count over the first `N` entries depends only on these
  entries.
* `offset_count_congr`: the partial count of `R` over the `K` entries from the index `M` on is the
  partial count of `R'` over its first `K` entries, if `R_{M+i} = R'_i` for `i < K`.
* `count_append`: `crossingCount (append R R') = crossingCount R + crossingCount R'`.
* `count_le_append_left`, `count_le_append_right`: each of the two counts is at most the count of
  the concatenation.
* `entry_append_left`, `entry_append_right`: an entry `R_k = r` of one of the two lists is the entry
  of the concatenation at the index `k`, respectively `length R + k` (the hypotheses `live`, `same`
  of `RHContourCount.entry_pole_contradiction` for a concatenation).
* `count_le_of_prefix`: if `length R ≤ length R'` and `R'_i = R_i` for `i < length R`, then
  `crossingCount R ≤ crossingCount R'`.

Every statement holds for arbitrary terms in an arbitrary context; the hypotheses of
`partial_count_congr`, `offset_count_congr` and `count_le_of_prefix` are the entry equalities in
their signatures. The module does not construct the concatenation of the root lists of the
characters of a modulus, and it does not derive `offSides` or `capped` for a concatenation from
its parts.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAppend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_length append_left append_right add_lt_left)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RHContourCount (bit_congr)
open scoped Fm

open private countBody countData count_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_countData {m : ℕ} (σ : Fin n → PTm m) (J S L U R : PTm n) :
    Syn.subst σ (countData J S L U R) = countData (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ L)
      (Syn.subst σ U) (Syn.subst σ R) := by
  simp only [countData, subst_pairT]

/-- The partial count over the first `N` entries depends only on these entries. -/
theorem partial_count_congr (J S L U R R' N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (entry (Syn.shift R) (var 0) ≐ entry (Syn.shift R') (var 0)))) :
    Γ ⊢[PRAAx] ap2 (sumF countBody) N (countData J S L U R) ≐
      ap2 (sumF countBody) N (countData J S L U R') := by
  refine LeanProofs.IPRA.sum_congr_bounded countBody countBody _ _ N (.allI (.impI ?_))
  simpa only [Syn.shift, subst_countData] using
    (count_body_at (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R)
      (var 0)).eqTrans
      ((bit_congr (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
        (Prf.impE h.allOpen.wk Prf.hyp0)).eqTrans
        (count_body_at (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R')
          (var 0)).eqSymm)

/-- The partial count of `R` over the `K` entries from the index `M` on is the partial count of
`R'` over its first `K` entries, if the entries agree. -/
theorem offset_count_congr (J S L U R R' M K : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      (entry (Syn.shift R) (Syn.shift M+var 0) ≐ entry (Syn.shift R') (var 0)))) :
    Γ ⊢[PRAAx] ap2 (sumF (offB countBody)) K (pairT M (countData J S L U R)) ≐
      ap2 (sumF countBody) K (countData J S L U R') := by
  refine LeanProofs.IPRA.sum_congr_bounded (offB countBody) countBody _ _ K (.allI (.impI ?_))
  simpa only [Syn.shift, subst_pairT, subst_countData] using
    (LeanProofs.IPRA.inst2_offB_pair countBody (var 0) (Syn.shift M)
      (countData (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R))).eqTrans
      ((count_body_at (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R)
        (Syn.shift M+var 0)).eqTrans
        ((bit_congr (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
          (Prf.impE h.allOpen.wk Prf.hyp0)).eqTrans
          (count_body_at (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R')
            (var 0)).eqSymm))

/-- **The count of a concatenation is the sum of the counts.** -/
theorem count_append (J S L U R R' : PTm n) :
    Γ ⊢[PRAAx] crossingCount J S L U (append R R') ≐
      crossingCount J S L U R+crossingCount J S L U R' := by
  have whole : Γ ⊢[PRAAx] crossingCount J S L U (append R R') ≐
      ap2 (sumF countBody) (length R+length R') (countData J S L U (append R R')) :=
    congrAp2 (sumF countBody) (append_length R R') (.eqRefl _)
  have split := LeanProofs.IPRA.sum_split (Γ := Γ) countBody (length R) (length R')
    (countData J S L U (append R R'))
  have first : Γ ⊢[PRAAx] ap2 (sumF countBody) (length R) (countData J S L U (append R R')) ≐
      crossingCount J S L U R := by
    refine partial_count_congr J S L U (append R R') R (length R) (.allI (.impI ?_))
    simpa only [Syn.shift, subst_append, subst_length] using
      append_left (b := Syn.shift R')
        (Prf.hyp0 : lt (var 0) (length (Syn.shift R)) :: Γ.map Fm.shift ⊢[PRAAx]
          lt (var 0) (length (Syn.shift R)))
  have second : Γ ⊢[PRAAx] ap2 (sumF (offB countBody)) (length R')
      (pairT (length R) (countData J S L U (append R R'))) ≐ crossingCount J S L U R' := by
    refine offset_count_congr J S L U (append R R') R' (length R) (length R') (.allI (.impI ?_))
    simpa only [Syn.shift, subst_append, subst_length] using
      append_right (a := Syn.shift R)
        (Prf.hyp0 : lt (var 0) (length (Syn.shift R')) :: Γ.map Fm.shift ⊢[PRAAx]
          lt (var 0) (length (Syn.shift R')))
  exact whole.eqTrans (split.eqTrans (congrAdd first second))

/-- The count of the first list is at most the count of the concatenation. -/
theorem count_le_append_left (J S L U R R' : PTm n) :
    Γ ⊢[PRAAx] le (crossingCount J S L U R) (crossingCount J S L U (append R R')) :=
  le_of_eq_add (d := crossingCount J S L U R') (count_append J S L U R R')

/-- The count of the second list is at most the count of the concatenation. -/
theorem count_le_append_right (J S L U R R' : PTm n) :
    Γ ⊢[PRAAx] le (crossingCount J S L U R') (crossingCount J S L U (append R R')) :=
  le_of_eq_add (d := crossingCount J S L U R)
    ((count_append J S L U R R').eqTrans (add_comm _ _))

/-- An entry of the first list is the entry of the concatenation at the same index. -/
theorem entry_append_left (R R' k r : PTm n) (live : Γ ⊢[PRAAx] lt k (length R))
    (same : Γ ⊢[PRAAx] entry R k ≐ r) :
    Γ ⊢[PRAAx] lt k (length (append R R')) ⋏ (entry (append R R') k ≐ r) :=
  .andI (lt_of_lt_of_le live
      (le_congr (.eqRefl _) (append_length R R').eqSymm (le_add_right (length R) (length R'))))
    ((append_left live).eqTrans same)

/-- An entry of the second list is the entry of the concatenation at the index moved by the length
of the first list. -/
theorem entry_append_right (R R' k r : PTm n) (live : Γ ⊢[PRAAx] lt k (length R'))
    (same : Γ ⊢[PRAAx] entry R' k ≐ r) :
    Γ ⊢[PRAAx] lt (length R+k) (length (append R R')) ⋏
      (entry (append R R') (length R+k) ≐ r) :=
  .andI (lt_congr (.eqRefl _) (append_length R R').eqSymm (add_lt_left (length R) live))
    ((append_right live).eqTrans same)

/-- **The count is monotone along a prefix.** -/
theorem count_le_of_prefix (J S L U R R' : PTm n) (hlen : Γ ⊢[PRAAx] le (length R) (length R'))
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length R)) ⟶
      (entry (Syn.shift R') (var 0) ≐ entry (Syn.shift R) (var 0)))) :
    Γ ⊢[PRAAx] le (crossingCount J S L U R) (crossingCount J S L U R') :=
  le_of_eq_add
    (d := ap2 (sumF (offB countBody)) (monus (length R') (length R))
      (pairT (length R) (countData J S L U R')))
    ((congrAp2 (sumF countBody) (eq_add_of_le hlen) (.eqRefl (countData J S L U R'))).eqTrans
      ((LeanProofs.IPRA.sum_split countBody (length R) (monus (length R') (length R))
        (countData J S L U R')).eqTrans
        (congrAdd (partial_count_congr J S L U R' R (length R) h) (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAppend
