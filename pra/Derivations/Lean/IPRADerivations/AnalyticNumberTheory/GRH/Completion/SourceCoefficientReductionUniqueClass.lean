import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueLayer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMember
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiPivotReduction

/-!
# Uniqueness on the pivot degrees in the intrinsic class of semi-invariant rows

For a packed shape `S` with the height bound `L = horizon S`, a cell `(q, c)` of the family table and a radix `b`, a buffer
`X` of horizon `H` is in the intrinsic class of the cell if (a degree is live if the canonical form of its coefficient is
not the zero code):

* (W) `cellLaw X H b S c q`: for all colours `τ` and all `k`, every live degree has the multiplicity `tableWeight S c τ k` of
  the variables of the colour `τ` and the column `k` in the rows below `q`;
* (R) `raisedClass X H b (rowColours S) q`: the column-raising derivations kill `X`;
* (M) `monomialLaw X H b L q`: every live degree is a monomial in the rows below `q` and the columns below `L`.

`roomLaw b S c` says that `tableWeight S c τ k + tableWeight S c τ (k + 1) + 1 < b` for all `τ` and `k`; it is a condition on the
radix only. None of the conditions refers to a table of coefficients.

Proved, for arbitrary terms in an arbitrary context, for a radix `b ≥ 2` with `roomLaw` and a cell `c` in the table:

* `leading_pivot`: a live degree `e` of a row of the class such that no live degree has a larger key
  (`SourceCoefficientReductionUniqueRowCode.orderKey`) is the pivot degree of a member of the family of the cell `(q, c)`;
* `class_uniqueness`: a row of the class whose coefficients at the pivot degrees `pivotColumns S b q c` are zero has only
  zero coefficients.

The proof of `class_uniqueness` is an induction on `j` for the bounded formula "every degree `e ≤ H` with
`(b ^ L) ^ q ≤ orderKey q e + j` has the coefficient zero"; the row and the cell are fixed parameters.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueClass

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotIdentity (pivotColumns subst_pivotColumns pivot_columns_at)
open SourceCoefficientReductionPivotMember (pivotDegree)
open SourceCoefficientReductionSemiClass (raisedClass subst_raisedClass rowNull)
open SourceCoefficientReductionSemiPivotNull (pivotNull subst_pivotNull)
open SourceCoefficientReductionUniqueChain
open SourceCoefficientReductionUniqueColumnSums (tableWeight subst_tableWeight table_weight_high)
open SourceCoefficientReductionUniqueIterate (digit_le_colour_digits)
open SourceCoefficientReductionUniqueLayer
open SourceCoefficientReductionUniqueMember
open SourceCoefficientReductionUniqueRowCode (orderKey subst_orderKey order_key_lt)
open SourceCoefficientReductionUniqueWeight (colourDigits subst_colourDigits)
open SourceCoefficientReductionUniqueWeightClass (weightAt subst_weightAt weight_at)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable
  (tableSize subst_tableSize columns subst_columns columnColours subst_columnColours rowColours subst_rowColours
    horizon subst_horizon familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The conditions -/

/-- For all colours `τ` and all `k`, every live degree of `X` has the multiplicity `tableWeight S c τ k`. -/
def cellLaw (X H b S c q : PTm n) : Fm PTm n :=
  .all (.all (weightAt (Syn.shift (Syn.shift X)) (Syn.shift (Syn.shift H)) (Syn.shift (Syn.shift b))
    (Syn.shift (Syn.shift (rowColours S))) (Syn.shift (var 0)) (var 0) (Syn.shift (Syn.shift q))
    (tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (var 0))))

ipra_subst cellLaw [subst_up_shift', subst_weightAt, subst_tableWeight, subst_rowColours]

theorem cell_law_at (X H b S c q τ k : PTm n) (h : Γ ⊢[PRAAx] cellLaw X H b S c q) :
    Γ ⊢[PRAAx] weightAt X H b (rowColours S) τ k q (tableWeight S c τ k) := by
  have row : Γ ⊢[PRAAx] .all (weightAt (Syn.shift X) (Syn.shift H) (Syn.shift b) (Syn.shift (rowColours S)) (Syn.shift τ)
      (var 0) (Syn.shift q) (tableWeight (Syn.shift S) (Syn.shift c) (Syn.shift τ) (var 0))) := by
    ipra_elim h at τ using [cellLaw, subst_up_shift', subst_weightAt, subst_tableWeight]
  ipra_elim row at k using [subst_weightAt, subst_tableWeight]

/-- For all colours `τ` and all `k` the two weights `tableWeight S c τ k` and `tableWeight S c τ (k + 1)` add up to less than
`b - 1`. -/
def roomLaw (b S c : PTm n) : Fm PTm n :=
  .all (.all (lt (succ (tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (var 0) +
    tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (succ (var 0))))
      (Syn.shift (Syn.shift b))))

ipra_subst roomLaw [subst_up_shift', subst_lt, subst_tableWeight, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

theorem room_law_at (b S c τ k : PTm n) (h : Γ ⊢[PRAAx] roomLaw b S c) :
    Γ ⊢[PRAAx] lt (succ (tableWeight S c τ k + tableWeight S c τ (succ k))) b := by
  have row : Γ ⊢[PRAAx] .all (lt (succ (tableWeight (Syn.shift S) (Syn.shift c) (Syn.shift τ) (var 0) +
      tableWeight (Syn.shift S) (Syn.shift c) (Syn.shift τ) (succ (var 0)))) (Syn.shift b)) := by
    ipra_elim h at τ using [roomLaw, subst_up_shift', subst_lt, subst_tableWeight, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ]
  ipra_elim row at k using [subst_lt, subst_tableWeight, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-- Every live degree of `X` is its part in the rows below `q` and the columns below `L`. -/
def monomialLaw (X H b L q : PTm n) : Fm PTm n :=
  .all (neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    lowDegree (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) ≐ var 0)

ipra_subst monomialLaw [subst_up_shift', subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
  subst_lowDegree]

theorem monomial_law_at (X H b L q e : PTm n) (h : Γ ⊢[PRAAx] monomialLaw X H b L q)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  ipra_elim h at e with [he] using [monomialLaw, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
    subst_lowDegree]

/-- A live degree is at most the horizon. -/
theorem live_inside (X H e : PTm n) (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] lt e (succ H) :=
  .orE (lt_or_le H e) (.botE _ (.impE he.wk ((recode_congr (exponent_outside X H e Prf.hyp0)).eqTrans
    (recode_eq _ qzero_canonical)))) (Order.lt_succ_of_le Prf.hyp0)

/-! ## The digits of the live degrees -/

private theorem digit_bound_at (X H b S c q d a k : PTm n) (cells : Γ ⊢[PRAAx] cellLaw X H b S c q)
    (room : Γ ⊢[PRAAx] roomLaw b S c) (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero))
    (ha : Γ ⊢[PRAAx] lt a q) : Γ ⊢[PRAAx] digitBound b k (horizon S) d a := by
  have weight := weight_at X H b (rowColours S) (entry (rowColours S) a) k q _ d
    (cell_law_at X H b S c q (entry (rowColours S) a) k cells) (live_inside X H d hd) hd
  have digit : Γ ⊢[PRAAx] le (dg b (pairT a k) d) (tableWeight S c (entry (rowColours S) a) k) :=
    le_congr (.eqRefl _) weight (digit_le_colour_digits b (rowColours S) (entry (rowColours S) a) k q d a ha (.eqRefl _))
  refine .andI ?_ (.impI ?_)
  · exact lt_of_le_of_lt (Common.succ_le_succ (le_trans digit (le_add_right _ _)))
      (room_law_at b S c (entry (rowColours S) a) k room)
  · exact le_antisymm (le_congr (.eqRefl _) (table_weight_high S c _ k Prf.hyp0) digit.wk) (zero_le _)

/-- The digit conditions of `SourceCoefficientReductionUniqueLayer` follow from the weights. -/
theorem digit_law_of_cell (X H b S c q : PTm n) (cells : Γ ⊢[PRAAx] cellLaw X H b S c q)
    (room : Γ ⊢[PRAAx] roomLaw b S c) : Γ ⊢[PRAAx] digitLaw X H b q (horizon S) := by
  unfold digitLaw
  ipra_enter [hd, ha] with [cells, room] using [subst_cellLaw, subst_roomLaw, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero, subst_horizon, subst_digitBound, subst_lt]
  refine .allI ?_
  have cells' := cells.shift
  have room' := room.shift
  have hd' := hd.shift
  have ha' := ha.shift
  simp [Fm.shift, subst_cellLaw, subst_roomLaw, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
    subst_lt] at cells' room' hd' ha' ⊢
  exact digit_bound_at _ _ _ _ _ _ _ _ (var 0) cells' room' hd' ha'

/-! ## A common bound of the colours -/

private def entryBody : PTm 2 := entry (var 1) (var 0)

private theorem entry_body_at (R j : PTm n) : inst2 entryBody j R = entry R j := by
  simp only [entryBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A bound above the colours of the rows below `q` and of the columns. -/
def colourBound (S q : PTm n) : PTm n :=
  succ (ap2 (sumF entryBody) q (rowColours S) + ap2 (sumF entryBody) (columns S) (columnColours S))

ipra_subst colourBound [subst_ap2, subst_rowColours, subst_columnColours, subst_columns, PTm.subst_add,
  ConciseIPRA.PTm.subst_succ]

private theorem entry_le_sum (R N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (entry R j) (ap2 (sumF entryBody) N R) := by
  have h := term_le_sum (Γ := Γ) entryBody (x := R) hj
  rwa [entry_body_at] at h

theorem row_colours_below (S q : PTm n) : Γ ⊢[PRAAx] coloursBelow (rowColours S) q (colourBound S q) := by
  unfold coloursBelow
  ipra_enter [ha] using [subst_colourBound, subst_rowColours]
  exact Order.lt_succ_of_le (le_trans (entry_le_sum _ _ (var 0) ha) (le_add_right _ _))

theorem column_colours_below (S q : PTm n) :
    Γ ⊢[PRAAx] coloursBelow (columnColours S) (columns S) (colourBound S q) := by
  unfold coloursBelow
  ipra_enter [ha] using [subst_colourBound, subst_columnColours, subst_columns]
  exact Order.lt_succ_of_le (le_trans (entry_le_sum _ _ (var 0) ha) (le_add_left _ _))

/-! ## The leading degree -/

section Leading

variable (X H b S c q e : PTm n)

private theorem weights_of_live (cells : Γ ⊢[PRAAx] cellLaw X H b S c q)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) (M : PTm n) :
    Γ ⊢[PRAAx] weightsMatch S c b q e M := by
  have inside := live_inside X H e he
  show Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift (succ (horizon S)))) ⟶ _))
  ipra_enter [hτ, hk] with [cells, he, inside] using [subst_cellLaw, subst_neg, subst_recode, subst_exponentCoefficient,
    subst_qzero, subst_lt, subst_rowColours, ConciseIPRA.PTm.subst_succ]
  exact (weight_at _ _ _ _ _ _ _ _ _ (cell_law_at _ _ _ _ _ _ (var 1) (var 0) cells) inside he).eqSymm

private theorem interlaced_of_leading (hb : Γ ⊢[PRAAx] le two b) (cells : Γ ⊢[PRAAx] cellLaw X H b S c q)
    (room : Γ ⊢[PRAAx] roomLaw b S c) (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q)
    (top : Γ ⊢[PRAAx] keyTop X H b (horizon S) q e)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] interlaced b (rowColours S) q (horizon S) e := by
  have law := digit_law_of_cell X H b S c q cells room
  unfold interlaced interlacedRow
  ipra_enter [hu, hk] with [hb, cells, room, raised, top, he, law] using [subst_cellLaw, subst_roomLaw,
    subst_raisedClass, subst_keyTop, subst_digitLaw, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
    subst_rowColours, subst_horizon, subst_lt, subst_le, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact leading_interlacing _ _ _ _ (var 0) _ _ (var 1) _ _ _ hb law raised (cell_law_at _ _ _ _ _ _ _ _ cells)
    (cell_law_at _ _ _ _ _ _ _ _ cells) (room_law_at _ _ _ _ _ room) top hu he

/-- A live degree of a row of the class such that no live degree has a larger key is the pivot degree of a member of the
family of the cell. -/
theorem leading_pivot (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (top : Γ ⊢[PRAAx] keyTop X H b (horizon S) q e)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] memberAt S b c q e := by
  have member := interlaced_member S b q e c (colourBound S q) hc
    (weights_of_live X H b S c q e cells he (colourBound S q))
    (interlaced_of_leading X H b S c q e hb cells room raised top he) (row_colours_below S q) (column_colours_below S q)
  ipra_eqSubsts (memberAt (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    with [.eqRefl S, .eqRefl b, .eqRefl c, .eqRefl q, monomial_law_at X H b (horizon S) q e mono he] from member
    using [subst_memberAt]

end Leading

/-! ## The induction over the keys -/

theorem pivot_null_at (X H Pv N s : PTm n) (h : Γ ⊢[PRAAx] pivotNull X H Pv N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] recode (exponentCoefficient X H (entry Pv s)) ≐ qzero := by
  ipra_elim h at s with [hs] using [pivotNull, subst_recode, subst_exponentCoefficient, subst_entry, subst_qzero]

private theorem null_at_member (X H b S c q e : PTm n)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c)))
    (member : Γ ⊢[PRAAx] memberAt S b c q e) : Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  refine member_elim S b c q e member ?_
  ipra_enter [pick] with [null] using [subst_pivotNull, subst_pivotColumns, subst_length, subst_familyAt,
    subst_recode, subst_exponentCoefficient, subst_qzero]
  refine Prf.eqTrans ?_ (pivot_null_at _ _ _ _ (var 0) null pick.andE₁)
  refine recode_congr ?_
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _, .eqRefl _, ((pivot_columns_at _ _ _ _ (var 0) pick.andE₁).eqTrans pick.andE₂).eqSymm]
    using [subst_exponentCoefficient]

/-- Every degree `e ≤ H` with `B ≤ orderKey q e + j` has the coefficient zero. -/
def keysNull (X H b L q B j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    (le (Syn.shift B) (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) + Syn.shift j) ⟶
      recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero))

ipra_subst keysNull [subst_up_shift', subst_lt, subst_le, subst_orderKey, PTm.subst_add, subst_recode,
  subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ]

theorem keys_null_at (X H b L q B j e : PTm n) (h : Γ ⊢[PRAAx] keysNull X H b L q B j) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + j)) : Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  ipra_elim h at e with [he, hk] using [keysNull, subst_le, subst_orderKey, PTm.subst_add, subst_recode,
    subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ]

private def keysSyntax (X H b L q B j : PTm n) : BFm n :=
  .all (succ H) (.imp
    (.le (Syn.shift B) (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) + Syn.shift j))
    (.eq (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0))) qzero))

private theorem keys_formula (X H b L q B j : PTm n) :
    formula (keysSyntax X H b L q B j) = keysNull X H b L q B j := rfl

private theorem later_key (X H b L q B j e d : PTm n) (ih : Γ ⊢[PRAAx] keysNull X H b L q B j)
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + succ j))
    (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero)) :
    Γ ⊢[PRAAx] le (orderKey b L q d) (orderKey b L q e) := by
  refine .orE (lt_or_le (orderKey b L q e) (orderKey b L q d)) ?_ Prf.hyp0
  have above : lt (orderKey b L q e) (orderKey b L q d) :: Γ ⊢[PRAAx]
      le (succ (orderKey b L q e)) (orderKey b L q d) := Prf.hyp0
  have far : lt (orderKey b L q e) (orderKey b L q d) :: Γ ⊢[PRAAx] le B (orderKey b L q d + j) :=
    le_trans hk.wk (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right j above))
  exact .botE _ (.impE hd.wk (keys_null_at X H b L q B j d ih.wk (live_inside X H d hd).wk far))

private theorem top_of_keys (X H b L q B j e : PTm n) (ih : Γ ⊢[PRAAx] keysNull X H b L q B j)
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + succ j)) : Γ ⊢[PRAAx] keyTop X H b L q e := by
  unfold keyTop
  ipra_enter [hd] with [ih, hk] using [subst_keysNull, subst_le, subst_orderKey, PTm.subst_add, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ]
  exact later_key _ _ _ _ _ _ _ _ (var 0) ih hk hd

section Uniqueness

variable (X H b S c q : PTm n)

private theorem keys_step_at (B j e : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c)))
    (ih : Γ ⊢[PRAAx] keysNull X H b (horizon S) q B j)
    (hk : Γ ⊢[PRAAx] le B (orderKey b (horizon S) q e + succ j)) :
    Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  refine .orE (eq_or_ne (recode (exponentCoefficient X H e)) qzero) Prf.hyp0 ?_
  exact null_at_member X H b S c q e null.wk
    (leading_pivot X H b S c q e hb.wk hc.wk cells.wk room.wk raised.wk mono.wk
      (top_of_keys X H b (horizon S) q B j e ih hk).wk Prf.hyp0)

private theorem keys_step (B j : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c)))
    (ih : Γ ⊢[PRAAx] keysNull X H b (horizon S) q B j) : Γ ⊢[PRAAx] keysNull X H b (horizon S) q B (succ j) := by
  unfold keysNull
  ipra_enter [he, hk] with [hb, hc, cells, room, raised, mono, null, ih] using [subst_cellLaw, subst_roomLaw,
    subst_raisedClass, subst_monomialLaw, subst_pivotNull, subst_pivotColumns, subst_length, subst_familyAt,
    subst_keysNull, subst_rowColours, subst_horizon, subst_tableSize, subst_lt, subst_le, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact keys_step_at _ _ _ _ _ _ _ _ (var 0) hb hc cells room raised mono null ih hk

private theorem keys_zero (L : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] keysNull X H b L q (pw (pw b L) q) zero := by
  unfold keysNull
  ipra_enter [he, hk] with [hb] using [subst_recode, subst_exponentCoefficient, subst_qzero, PTm.subst_pred, pw,
    subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact le_lt_absurd _ (le_congr (.eqRefl _) (add_zero _) hk) (order_key_lt _ _ _ (var 0) hb)

private theorem keys_all (j : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c))) :
    Γ ⊢[PRAAx] keysNull X H b (horizon S) q (pw (pw b (horizon S)) q) j := by
  let P : Fm PTm (n + 1) := keysNull (Syn.shift X) (Syn.shift H) (Syn.shift b) (horizon (Syn.shift S)) (Syn.shift q)
    (pw (pw (Syn.shift b) (horizon (Syn.shift S))) (Syn.shift q)) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_keysNull, subst_horizon, pw, subst_ap2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using keys_zero X H b q (horizon S) (Common.pos_of_two_le hb)
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_keysNull, subst_horizon, pw, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, hc, cells, room, raised, mono, null] using [subst_cellLaw, subst_roomLaw,
      subst_raisedClass, subst_monomialLaw, subst_pivotNull, subst_pivotColumns, subst_length, subst_familyAt,
      subst_rowColours, subst_horizon, subst_tableSize, subst_lt, subst_le, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact keys_step _ _ _ _ _ _ _ (var 0) hb hc cells room raised mono null ih
  have all : Γ ⊢[PRAAx] .all P := induction_of_formula _ (keys_formula _ _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_keysNull, subst_horizon, pw, subst_ap2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE j

/-- A row of the intrinsic class of the cell `(q, c)` whose coefficients at the pivot degrees of the family are zero has
only zero coefficients. -/
theorem class_uniqueness (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c))) : Γ ⊢[PRAAx] rowNull X H := by
  have law := keys_all X H b S c q (pw (pw b (horizon S)) q) hb hc cells room raised mono null
  unfold rowNull
  ipra_enter [he] with [law] using [subst_keysNull, subst_horizon, pw, subst_ap2]
  exact keys_null_at _ _ _ _ _ _ _ (var 0) law he (le_add_left _ _)

end Uniqueness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueClass
