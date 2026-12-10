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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotIdentity (pivotColumns pivot_columns_at)
open SourceCoefficientReductionSemiClass (raisedClass rowNull)
open SourceCoefficientReductionSemiPivotNull (pivotNull)
open SourceCoefficientReductionUniqueChain
open SourceCoefficientReductionUniqueColumnSums (tableWeight table_weight_high)
open SourceCoefficientReductionUniqueIterate (digit_le_colour_digits)
open SourceCoefficientReductionUniqueLayer
open SourceCoefficientReductionUniqueMember
open SourceCoefficientReductionUniqueRowCode (orderKey order_key_lt)
open SourceCoefficientReductionUniqueWeightClass (weightAt weight_at)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable (tableSize columns columnColours rowColours horizon familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The conditions -/

/-- For all colours `τ` and all `k`, every live degree of `X` has the multiplicity `tableWeight S c τ k`. -/
def cellLaw (X H b S c q : PTm n) : Fm PTm n :=
  .all (.all (weightAt (Syn.shift (Syn.shift X)) (Syn.shift (Syn.shift H)) (Syn.shift (Syn.shift b))
    (Syn.shift (Syn.shift (rowColours S))) (Syn.shift (var 0)) (var 0) (Syn.shift (Syn.shift q))
    (tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (var 0))))

ipra_subst cellLaw [subst_up_shift']

theorem cell_law_at (X H b S c q τ k : PTm n) (h : Γ ⊢[PRAAx] cellLaw X H b S c q) :
    Γ ⊢[PRAAx] weightAt X H b (rowColours S) τ k q (tableWeight S c τ k) := by
  ipra_elims h at [τ, k] using [cellLaw]

/-- For all colours `τ` and all `k` the two weights `tableWeight S c τ k` and `tableWeight S c τ (k + 1)` add up to less than
`b - 1`. -/
def roomLaw (b S c : PTm n) : Fm PTm n :=
  .all (.all (lt (succ (tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (var 0) +
    tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (succ (var 0))))
      (Syn.shift (Syn.shift b))))

ipra_subst roomLaw [subst_up_shift']

theorem room_law_at (b S c τ k : PTm n) (h : Γ ⊢[PRAAx] roomLaw b S c) :
    Γ ⊢[PRAAx] lt (succ (tableWeight S c τ k + tableWeight S c τ (succ k))) b := by
  ipra_elims h at [τ, k] using [roomLaw]

/-- Every live degree of `X` is its part in the rows below `q` and the columns below `L`. -/
def monomialLaw (X H b L q : PTm n) : Fm PTm n :=
  .all (neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    lowDegree (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) ≐ var 0)

ipra_subst monomialLaw [subst_up_shift']

theorem monomial_law_at (X H b L q e : PTm n) (h : Γ ⊢[PRAAx] monomialLaw X H b L q)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  ipra_elim h at e with [he] using [monomialLaw]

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
  have digit := le_congr (.eqRefl _) weight (digit_le_colour_digits b (rowColours S) (entry (rowColours S) a) k q d a ha (.eqRefl _))
  refine .andI (lt_of_le_of_lt (Common.succ_le_succ (le_trans digit (le_add_right _ _)))
      (room_law_at b S c (entry (rowColours S) a) k room))
    (.impI (le_antisymm (le_congr (.eqRefl _) (table_weight_high S c _ k Prf.hyp0) digit.wk) (zero_le _)))

/-- The digit conditions of `SourceCoefficientReductionUniqueLayer` follow from the weights. -/
theorem digit_law_of_cell (X H b S c q : PTm n) (cells : Γ ⊢[PRAAx] cellLaw X H b S c q)
    (room : Γ ⊢[PRAAx] roomLaw b S c) : Γ ⊢[PRAAx] digitLaw X H b q (horizon S) := by
  unfold digitLaw
  ipra_enter [hd, ha] with [cells, room]
  ipra_enter with [cells, room, hd, ha]
  exact digit_bound_at _ _ _ _ _ _ _ _ (var 0) cells room hd ha

/-! ## A common bound of the colours -/

private def entryBody : PTm 2 := entry (var 1) (var 0)

/-- A bound above the colours of the rows below `q` and of the columns. -/
def colourBound (S q : PTm n) : PTm n :=
  succ (ap2 (sumF entryBody) q (rowColours S) + ap2 (sumF entryBody) (columns S) (columnColours S))

ipra_subst colourBound

private theorem entry_le_sum (R N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (entry R j) (ap2 (sumF entryBody) N R) := by
  simpa [entryBody, inst2] using term_le_sum (Γ := Γ) entryBody (x := R) hj

theorem row_colours_below (S q : PTm n) : Γ ⊢[PRAAx] coloursBelow (rowColours S) q (colourBound S q) := by
  unfold coloursBelow
  ipra_enter [ha]
  exact Order.lt_succ_of_le (le_trans (entry_le_sum _ _ (var 0) ha) (le_add_right _ _))

theorem column_colours_below (S q : PTm n) :
    Γ ⊢[PRAAx] coloursBelow (columnColours S) (columns S) (colourBound S q) := by
  unfold coloursBelow
  ipra_enter [ha]
  exact Order.lt_succ_of_le (le_trans (entry_le_sum _ _ (var 0) ha) (le_add_left _ _))

/-! ## The leading degree -/

section Leading

variable (X H b S c q e : PTm n)

/-- A live degree of a row of the class such that no live degree has a larger key is the pivot degree of a member of the
family of the cell. -/
theorem leading_pivot (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (top : Γ ⊢[PRAAx] keyTop X H b (horizon S) q e)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] memberAt S b c q e := by
  have weights : Γ ⊢[PRAAx] weightsMatch S c b q e (colourBound S q) := by
    have inside := live_inside X H e he
    show Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (colourBound S q)) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift (succ (horizon S)))) ⟶ _))
    ipra_enter [hτ, hk] with [cells, he, inside]
    exact (weight_at _ _ _ _ _ _ _ _ _ (cell_law_at _ _ _ _ _ _ (var 1) (var 0) cells) inside he).eqSymm
  have inter : Γ ⊢[PRAAx] interlaced b (rowColours S) q (horizon S) e := by
    have law := digit_law_of_cell X H b S c q cells room
    unfold interlaced interlacedRow
    ipra_enter [hu, hk] with [hb, cells, room, raised, top, he, law]
    exact leading_interlacing _ _ _ _ (var 0) _ _ (var 1) _ _ _ hb law raised (cell_law_at _ _ _ _ _ _ _ _ cells)
      (cell_law_at _ _ _ _ _ _ _ _ cells) (room_law_at _ _ _ _ _ room) top hu he
  have member := interlaced_member S b q e c (colourBound S q) hc weights inter
    (row_colours_below S q) (column_colours_below S q)
  ipra_eqSubsts (memberAt (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    with [.eqRefl S, .eqRefl b, .eqRefl c, .eqRefl q, monomial_law_at X H b (horizon S) q e mono he] from member

end Leading

/-! ## The induction over the keys -/

theorem pivot_null_at (X H Pv N s : PTm n) (h : Γ ⊢[PRAAx] pivotNull X H Pv N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] recode (exponentCoefficient X H (entry Pv s)) ≐ qzero := by
  ipra_elim h at s with [hs] using [pivotNull]

private theorem null_at_member (X H b S c q e : PTm n)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c)))
    (member : Γ ⊢[PRAAx] memberAt S b c q e) : Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  refine member_elim S b c q e member ?_
  ipra_enter [pick] with [null] using [subst_familyAt]
  refine Prf.eqTrans ?_ (pivot_null_at _ _ _ _ (var 0) null pick.andE₁)
  refine recode_congr ?_
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _, .eqRefl _, ((pivot_columns_at _ _ _ _ (var 0) pick.andE₁).eqTrans pick.andE₂).eqSymm]

/-- Every degree `e ≤ H` with `B ≤ orderKey q e + j` has the coefficient zero. -/
def keysNull (X H b L q B j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    (le (Syn.shift B) (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) + Syn.shift j) ⟶
      recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero))

ipra_subst keysNull [subst_up_shift']

theorem keys_null_at (X H b L q B j e : PTm n) (h : Γ ⊢[PRAAx] keysNull X H b L q B j) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + j)) : Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  ipra_elim h at e with [he, hk] using [keysNull]

private def keysSyntax (X H b L q B j : PTm n) : BFm n :=
  .all (succ H) (.imp
    (.le (Syn.shift B) (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) + Syn.shift j))
    (.eq (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0))) qzero))

private theorem later_key (X H b L q B j e d : PTm n) (ih : Γ ⊢[PRAAx] keysNull X H b L q B j)
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + succ j))
    (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero)) :
    Γ ⊢[PRAAx] le (orderKey b L q d) (orderKey b L q e) := by
  ipra_cases lt_or_le (orderKey b L q e) (orderKey b L q d) as [above, hle] with [ih, hk, hd]
  · exact .botE _ (.impE hd (keys_null_at X H b L q B j d ih (live_inside X H d hd) (by ipra_le! with [hk, above])))
  · exact hle

private theorem top_of_keys (X H b L q B j e : PTm n) (ih : Γ ⊢[PRAAx] keysNull X H b L q B j)
    (hk : Γ ⊢[PRAAx] le B (orderKey b L q e + succ j)) : Γ ⊢[PRAAx] keyTop X H b L q e := by
  unfold keyTop
  ipra_enter [hd] with [ih, hk]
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
  ipra_cases eq_or_ne (recode (exponentCoefficient X H e)) qzero as [hz, live]
    with [hb, hc, cells, room, raised, mono, null, ih, hk]
  · exact hz
  · exact null_at_member X H b S c q e null
      (leading_pivot X H b S c q e hb hc cells room raised mono (top_of_keys X H b (horizon S) q B j e ih hk) live)

private theorem keys_step (B j : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c)))
    (ih : Γ ⊢[PRAAx] keysNull X H b (horizon S) q B j) : Γ ⊢[PRAAx] keysNull X H b (horizon S) q B (succ j) := by
  unfold keysNull
  ipra_enter [he, hk] with [hb, hc, cells, room, raised, mono, null, ih] using [subst_familyAt]
  exact keys_step_at _ _ _ _ _ _ _ _ (var 0) hb hc cells room raised mono null ih hk

private theorem keys_all (j : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c))) :
    Γ ⊢[PRAAx] keysNull X H b (horizon S) q (pw (pw b (horizon S)) q) j := by
  let P : Fm PTm (n + 1) := keysNull (Syn.shift X) (Syn.shift H) (Syn.shift b) (horizon (Syn.shift S)) (Syn.shift q)
    (pw (pw (Syn.shift b) (horizon (Syn.shift S))) (Syn.shift q)) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    have hbPos := Common.pos_of_two_le hb
    have z0 : Γ ⊢[PRAAx] keysNull X H b (horizon S) q (pw (pw b (horizon S)) q) zero := by
      unfold keysNull
      ipra_enter [he, hk] with [hbPos]
      exact le_lt_absurd _ (le_congr (.eqRefl _) (add_zero _) hk) (order_key_lt _ _ _ (var 0) hbPos)
    simpa [P, Syn.inst_zero, Syn.subst_inst_shift] using z0
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp [P, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hb, hc, cells, room, raised, mono, null] using [subst_familyAt]
    exact keys_step _ _ _ _ _ _ _ (var 0) hb hc cells room raised mono null ih
  have all : Γ ⊢[PRAAx] .all P :=
    induction_of_formula (keysSyntax (Syn.shift X) (Syn.shift H) (Syn.shift b) (horizon (Syn.shift S)) (Syn.shift q)
      (pw (pw (Syn.shift b) (horizon (Syn.shift S))) (Syn.shift q)) (var 0)) (P := P) rfl h0 (step1_of_all step)
  simpa [P, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j

/-- A row of the intrinsic class of the cell `(q, c)` whose coefficients at the pivot degrees of the family are zero has
only zero coefficients. -/
theorem class_uniqueness (hb : Γ ⊢[PRAAx] le two b) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (cells : Γ ⊢[PRAAx] cellLaw X H b S c q) (room : Γ ⊢[PRAAx] roomLaw b S c)
    (raised : Γ ⊢[PRAAx] raisedClass X H b (rowColours S) q) (mono : Γ ⊢[PRAAx] monomialLaw X H b (horizon S) q)
    (null : Γ ⊢[PRAAx] pivotNull X H (pivotColumns S b q c) (length (familyAt S q c))) : Γ ⊢[PRAAx] rowNull X H := by
  have law := keys_all X H b S c q (pw (pw b (horizon S)) q) hb hc cells room raised mono null
  unfold rowNull
  ipra_enter [he] with [law]
  exact keys_null_at _ _ _ _ _ _ _ (var 0) law he (le_add_left _ _)

end Uniqueness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueClass
