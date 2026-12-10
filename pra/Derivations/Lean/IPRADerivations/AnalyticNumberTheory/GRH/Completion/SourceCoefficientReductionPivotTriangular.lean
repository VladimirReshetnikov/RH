import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotMember
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-!
# The filling polynomials of a cell of the family table are unitriangular at their pivot degrees

For a packed shape `S`, a radix `succ T`, a row count `q` and a height ordinal `c`, let `F` be the
family `familyAt S q c`. `memberCoefficient S T c W e` is the coefficient of degree `e` of the
filling polynomial of the word `W` (the fold of all `columns S` columns of `memberFilling S c W`
at the radix `succ T`), and `pivotDegree S (succ T) c W` is the Kronecker exponent of the product
of the diagonal terms of its minors.

`pivot_table`: for arbitrary terms `S`, `T`, `q` in an arbitrary context, in every cell `c` of the
table whose height total is at most `T`, and for all member indices `t ≤ s`,

    memberCoefficient S T c F[t] (pivotDegree S (succ T) c F[s]) = delta t s.

So the polynomial of a member has coefficient one at its own pivot degree and coefficient zero at
the pivot degrees of the later members of the raw list. `pivot_cell_at` is the same statement at
given indices. Both are unconditional.

The proof is a bounded induction on `q` over the recurrence of the table. In the seed table the
only member is the empty word of the cell zero, with the constant polynomial one. A member `s` of
the cell `(r + 1, c)` borders a member of a child cell, and its pivot degree is the child pivot
degree plus the top exponent of its branch; at that degree the row projection is the upper row
code of the branch (`SourceCoefficientReductionPivotProduct.child_top_coefficient`). For a member
`t` of the same branch the coefficient is the child coefficient
(`product_top_coefficient`) and the induction hypothesis applies in the child cell. For a member
`t` of an earlier branch the upper row code is smaller
(`SourceCoefficientReductionPivotBranchOrder.upper_row_code_increasing`), so the coefficient
vanishes (`product_above_zero`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotTriangular

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalCurveFibers (gaussian_one_nonzero)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open SourceCoefficientReductionPivotBranchOrder (upper_row_code_increasing)
open SourceCoefficientReductionPivotDigits (projection_congr)
open SourceCoefficientReductionPivotMember
  (memberFilling member_height_at pivotBody columnPivot column_pivot_zero pivotPrefix pivotDegree
    pivot_column_body_at stageLabelBound heightTotal height_total_prefix height_total_child branchIndex
    childIndex childCell memberWord childWord member_child_live member_border_layout pivot_degree_border
    member_branch_le member_child_lt)
open SourceCoefficientReductionPivotPrefix (topPrefix heightPrefix upper_prefix_full)
open SourceCoefficientReductionPivotProduct
  (prefixCoefficient prefix_coefficient_congr child_top_coefficient product_top_coefficient product_above_zero)
open SourceCoefficientReductionPivotSeed (zeroHeights zero_height_coefficient seed_height_zero seed_member)
open TerminalBorderingColumns (columnCount exponentRadix input_column_count)
open TerminalBorderingProjectedExponent (upperRowCode)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_familyAt)
open TerminalSourceFamilyTable (tableSize profile familyAt columns childAddress)
open TerminalSourceRawBranchLayout (rawBranchWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The coefficient reader and the statement -/

/-- The coefficient of degree `e` of the filling polynomial of the word `W` in the cell `c`, at the
radix `succ T`. -/
def memberCoefficient (S T c W e : PTm n) : PTm n :=
  prefixCoefficient (memberFilling S c W) (succ T) (columns S) e

ipra_subst memberCoefficient

/-- At the pivot degree of the member `s` of the cell `(q, c)`, the members `t ≤ s` have the
coefficients `delta t s`. -/
def pivotRowLaw (S T q c s : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ s)) ⟶
    memberCoefficient (Syn.shift S) (Syn.shift T) (Syn.shift c)
        (entry (familyAt (Syn.shift S) (Syn.shift q) (Syn.shift c)) (var 0))
        (pivotDegree (Syn.shift S) (succ (Syn.shift T)) (Syn.shift c)
          (entry (familyAt (Syn.shift S) (Syn.shift q) (Syn.shift c)) (Syn.shift s))) ≐
      delta (var 0) (Syn.shift s))

/-- The law `pivotRowLaw` at every member of the cell `(q, c)`. -/
def pivotCellLaw (S T q c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (familyAt S q c))) ⟶
    pivotRowLaw (Syn.shift S) (Syn.shift T) (Syn.shift q) (Syn.shift c) (var 0))

/-- The law `pivotCellLaw` in every cell of the table with row count `q` whose height total is at
most `T`. -/
def pivotTableLaw (S T q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableSize S)) ⟶ (le (heightTotal (Syn.shift S) (var 0)) (Syn.shift T) ⟶
    pivotCellLaw (Syn.shift S) (Syn.shift T) (Syn.shift q) (var 0)))

ipra_subst pivotRowLaw [subst_up_shift', subst_familyAt]
ipra_subst pivotCellLaw [subst_up_shift', subst_familyAt]
ipra_subst pivotTableLaw [subst_up_shift']

private def tableSyntax (S T q : PTm n) : BFm n :=
  let S₁ := Syn.shift S
  let T₁ := Syn.shift T
  let q₁ := Syn.shift q
  let c₁ : PTm (n + 1) := var 0
  let S₃ := Syn.shift (Syn.shift S₁)
  let T₃ := Syn.shift (Syn.shift T₁)
  let q₃ := Syn.shift (Syn.shift q₁)
  let c₃ := Syn.shift (Syn.shift c₁)
  let s₂ : PTm (n + 1 + 1) := var 0
  let s₃ := Syn.shift s₂
  .all (tableSize S) (.imp (.le (heightTotal S₁ c₁) T₁)
    (.all (length (familyAt S₁ q₁ c₁)) (.all (succ s₂)
      (.eq (memberCoefficient S₃ T₃ c₃ (entry (familyAt S₃ q₃ c₃) (var 0))
          (pivotDegree S₃ (succ T₃) c₃ (entry (familyAt S₃ q₃ c₃) s₃)))
        (delta (var 0) s₃)))))

/-- Read the table law at a cell and two member indices. -/
theorem pivot_table_at (S T q c t s : PTm n) (all : Γ ⊢[PRAAx] pivotTableLaw S T q)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (radix : Γ ⊢[PRAAx] le (heightTotal S c) T)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c))) (ht : Γ ⊢[PRAAx] lt t (succ s)) :
    Γ ⊢[PRAAx] memberCoefficient S T c (entry (familyAt S q c) t)
      (pivotDegree S (succ T) c (entry (familyAt S q c) s)) ≐ delta t s := by
  have cell : Γ ⊢[PRAAx] pivotCellLaw S T q c := by
    ipra_elim all at c with [hc, radix] using [pivotTableLaw]
  have row : Γ ⊢[PRAAx] pivotRowLaw S T q c s := by
    ipra_elim cell at s with [hs] using [pivotCellLaw, subst_familyAt]
  ipra_elim row at t with [ht] using [pivotRowLaw, subst_familyAt]

/-! ## Congruences -/

/-- The coefficient reader of a fold respects equal column counts and equal degrees. -/
theorem prefix_coefficient_columns (F b : PTm n) {d d' e e' : PTm n} (hd : Γ ⊢[PRAAx] d ≐ d')
    (he : Γ ⊢[PRAAx] e ≐ e') : Γ ⊢[PRAAx] prefixCoefficient F b d e ≐ prefixCoefficient F b d' e' := by
  ipra_congr (prefixCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl F, .eqRefl b, hd, he]

private theorem height_cell_congr (S j : PTm n) {c c' : PTm n} (h : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] tableRowHeight S c j ≐ tableRowHeight S c' j := by
  ipra_congr (tableRowHeight (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl S, h, .eqRefl j]

private theorem child_index_congr (S r c : PTm n) {t s : PTm n} (h : Γ ⊢[PRAAx] t ≐ s) :
    Γ ⊢[PRAAx] childIndex S r c t ≐ childIndex S r c s := by
  ipra_congr (childIndex (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl S, .eqRefl r, .eqRefl c, h]

/-! ## The identity entries -/

private theorem delta_of_eq (t s : PTm n) (h : Γ ⊢[PRAAx] t ≐ s) : Γ ⊢[PRAAx] delta t s ≐ qone :=
  Analysis.RationalArithmetic.select_one _ _ _ (eqb_of_eq h)

private theorem delta_of_ne (t s : PTm n) (h : Γ ⊢[PRAAx] neg (t ≐ s)) : Γ ⊢[PRAAx] delta t s ≐ qzero :=
  Analysis.RationalArithmetic.select_zero _ _ _ (eqb_of_ne h)

private theorem ne_of_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl b) h.wk))

/-! ## The seed table -/

private theorem flat_heights (S c W : PTm n) (h0 : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] zeroHeights (memberFilling S c W) (columns S) := by
  unfold zeroHeights
  ipra_enter [hj] with [h0]
  exact (member_height_at _ _ _ (var 0) hj).eqTrans
    ((height_cell_congr _ (var 0) h0).eqTrans (seed_height_zero _ (var 0) hj))

private theorem flat_coefficient (S T c W : PTm n) (h0 : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] memberCoefficient S T c W zero ≐ qone :=
  zero_height_coefficient (memberFilling S c W) (succ T) (columns S) (flat_heights S c W h0)

private theorem flat_pivot (S b c W : PTm n) (h0 : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] pivotDegree S b c W ≐ zero := by
  unfold pivotDegree pivotPrefix
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hj] with [h0]
  exact (pivot_column_body_at _ _ _ _ (var 0)).eqTrans
    ((congrAp2 (sumF pivotBody) ((height_cell_congr _ (var 0) h0).eqTrans (seed_height_zero _ (var 0) hj))
      (.eqRefl _)).eqTrans (column_pivot_zero _ _))

private theorem seed_pivot (S T c t s : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S zero c))) (ht : Γ ⊢[PRAAx] lt t (succ s)) :
    Γ ⊢[PRAAx] memberCoefficient S T c (entry (familyAt S zero c) t)
      (pivotDegree S (succ T) c (entry (familyAt S zero c) s)) ≐ delta t s :=
  let seed := seed_member S c s hc hs
  let t0 := le_antisymm (le_congr (.eqRefl t) seed.andE₂ (Order.le_of_lt_succ ht)) (zero_le _)
  (prefix_coefficient_congr _ _ _ (flat_pivot S (succ T) c (entry (familyAt S zero c) s) seed.andE₁)).eqTrans
    ((flat_coefficient S T c (entry (familyAt S zero c) t) seed.andE₁).eqTrans
      (delta_of_eq t s (t0.eqTrans seed.andE₂.eqSymm)).eqSymm)

private theorem seed_table (S T : PTm n) : Γ ⊢[PRAAx] pivotTableLaw S T zero := by
  unfold pivotTableLaw pivotCellLaw pivotRowLaw
  ipra_enter [hc, radix, hs, ht] using [subst_familyAt]
  exact seed_pivot _ _ (var 2) (var 0) (var 1) hc hs ht

/-! ## The step: a member of the next stage -/

/-- The row projection of the pivot degree of a member of the cell `(r + 1, c)` is the upper row
code of its branch, if the table law holds at the row count `r`. -/
private theorem pivot_projection (S T r c s : PTm n) (prev : Γ ⊢[PRAAx] pivotTableLaw S T r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (radix : Γ ⊢[PRAAx] le (heightTotal S c) T)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) (pivotDegree S (succ T) c (memberWord S r c s)) (stageLabelBound S r) r
        (exponentRadix (profile S r c)) ≐ upperRowCode (profile S r c) (rawBranchWord S r c s) :=
  let live := member_child_live S r c s hc hs
  let colEq : Γ ⊢[PRAAx] columnCount (profile S r c) ≐ columns S := input_column_count _ _ _ _ _
  let one := (prefix_coefficient_columns _ _ colEq (.eqRefl _)).eqTrans
    ((pivot_table_at S T r (childCell S r c s) (childIndex S r c s) (childIndex S r c s) prev live.andE₂.andE₂
      (le_trans (height_total_child S r c (rawBranchWord S r c s)) radix) live.andE₂.andE₁
      (Order.lt_succ_of_le (le_refl _))).eqTrans (delta_of_eq _ _ (.eqRefl _)))
  let lift := child_top_coefficient _ _ _ (profile S r c) (rawBranchWord S r c s) r (stageLabelBound S r) T
    (columnCount (profile S r c)) (pivotDegree S (succ T) (childCell S r c s) (childWord S r c s))
    (member_border_layout S r c s hc hs) (le_congr (height_total_prefix S r c) (.eqRefl T) radix) (le_refl _)
    (.impI (.impE gaussian_one_nonzero (one.wk.eqSymm.eqTrans Prf.hyp0)))
  (projection_congr (succ T) (stageLabelBound S r) r (exponentRadix (profile S r c))
    (pivot_degree_border S (succ T) r c s hc hs)).eqTrans
      (lift.andE₂.eqTrans (upper_prefix_full (profile S r c) (rawBranchWord S r c s)))

/-- A member of an earlier branch has coefficient zero at the pivot degree of `s`. -/
private theorem earlier_branch_pivot (S T r c t s : PTm n) (prev : Γ ⊢[PRAAx] pivotTableLaw S T r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (radix : Γ ⊢[PRAAx] le (heightTotal S c) T)
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c)))
    (order : Γ ⊢[PRAAx] lt (branchIndex S r c t) (branchIndex S r c s)) :
    Γ ⊢[PRAAx] memberCoefficient S T c (memberWord S r c t) (pivotDegree S (succ T) c (memberWord S r c s)) ≐
      delta t s := by
  have colEq : Γ ⊢[PRAAx] columnCount (profile S r c) ≐ columns S := input_column_count _ _ _ _ _
  have vanish := product_above_zero _ _ _ (profile S r c) (rawBranchWord S r c t) r (stageLabelBound S r) T
    (pivotDegree S (succ T) c (memberWord S r c s)) (member_border_layout S r c t hc ht)
    (le_congr (height_total_prefix S r c) (.eqRefl T) radix)
    (lt_congr (.eqRefl _) (pivot_projection S T r c s prev hc radix hs).eqSymm
      (upper_row_code_increasing (profile S r c) (branchIndex S r c t) (branchIndex S r c s) order
        (member_child_live S r c s hc hs).andE₁))
  have ne : Γ ⊢[PRAAx] neg (t ≐ s) := .impI (lt_irrefl _ _ (lt_congr
    (by ipra_congr (branchIndex (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl S, .eqRefl r, .eqRefl c, Prf.hyp0])
    (.eqRefl _) order.wk))
  exact (prefix_coefficient_columns _ _ colEq.eqSymm (.eqRefl _)).eqTrans (vanish.eqTrans (delta_of_ne t s ne).eqSymm)

/-- A member of the same branch has the coefficient of its child at the child pivot degree. -/
private theorem same_branch_pivot (S T r c t s : PTm n) (prev : Γ ⊢[PRAAx] pivotTableLaw S T r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (radix : Γ ⊢[PRAAx] le (heightTotal S c) T)
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c))) (hts : Γ ⊢[PRAAx] le t s)
    (same : Γ ⊢[PRAAx] branchIndex S r c t ≐ branchIndex S r c s) :
    Γ ⊢[PRAAx] memberCoefficient S T c (memberWord S r c t) (pivotDegree S (succ T) c (memberWord S r c s)) ≐
      delta t s := by
  have colEq : Γ ⊢[PRAAx] columnCount (profile S r c) ≐ columns S := input_column_count _ _ _ _ _
  have wEq : Γ ⊢[PRAAx] rawBranchWord S r c t ≐ rawBranchWord S r c s :=
    entry_congr (.eqRefl (interlacingWords (profile S r c))) same
  have cEq : Γ ⊢[PRAAx] childCell S r c t ≐ childCell S r c s := by
    unfold childCell
    ipra_congr (childAddress (var 0) (var 1) : PTm 2) with [.eqRefl (profile S r c), wEq]
  have topEq : Γ ⊢[PRAAx] topPrefix (succ T) (profile S r c) (rawBranchWord S r c t) r (columnCount (profile S r c)) ≐
      topPrefix (succ T) (profile S r c) (rawBranchWord S r c s) r (columnCount (profile S r c)) := by
    ipra_congr (topPrefix (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (succ T), .eqRefl (profile S r c), wEq, .eqRefl r, .eqRefl (columnCount (profile S r c))]
  have degree := (pivot_degree_border S (succ T) r c s hc hs).eqTrans (congrAdd (.eqRefl _) topEq.eqSymm)
  have uEq : Γ ⊢[PRAAx] upperRowCode (profile S r c) (rawBranchWord S r c s) ≐
      upperRowCode (profile S r c) (rawBranchWord S r c t) := by
    ipra_congr (upperRowCode (var 0) (var 1) : PTm 2) with [.eqRefl (profile S r c), wEq.eqSymm]
  have top := (projection_congr (succ T) (stageLabelBound S r) r (exponentRadix (profile S r c)) degree.eqSymm).eqTrans
    ((pivot_projection S T r c s prev hc radix hs).eqTrans uEq)
  have shift := product_top_coefficient _ _ _ (profile S r c) (rawBranchWord S r c t) r (stageLabelBound S r) T
    (pivotDegree S (succ T) (childCell S r c s) (childWord S r c s)) (member_border_layout S r c t hc ht)
    (le_congr (height_total_prefix S r c) (.eqRefl T) radix) top
  have liveT := member_child_live S r c t hc ht; have liveS := member_child_live S r c s hc hs
  have lenEq : Γ ⊢[PRAAx] length (familyAt S r (childCell S r c s)) ≐ length (familyAt S r (childCell S r c t)) := by
    ipra_congr (length (familyAt (var 0) (var 1) (var 2)) : PTm 3) with [.eqRefl S, .eqRefl r, cEq.eqSymm]
    using [subst_familyAt]
  have idxLe : Γ ⊢[PRAAx] le (childIndex S r c t) (childIndex S r c s) :=
    .orE (lt_or_eq_of_le hts)
      (le_of_lt (member_child_lt S r c t s hc.wk ht.wk hs.wk same.wk Prf.hyp0))
      (le_congr (.eqRefl _) (child_index_congr S r c Prf.hyp0) (le_refl _))
  have ih := pivot_table_at S T r (childCell S r c t) (childIndex S r c t) (childIndex S r c s) prev
    liveT.andE₂.andE₂ (le_trans (height_total_child S r c (rawBranchWord S r c t)) radix)
    (lt_congr (.eqRefl _) lenEq liveS.andE₂.andE₁) (Order.lt_succ_of_le idxLe)
  have degreeChild : Γ ⊢[PRAAx] pivotDegree S (succ T) (childCell S r c s) (childWord S r c s) ≐
      pivotDegree S (succ T) (childCell S r c t) (entry (familyAt S r (childCell S r c t)) (childIndex S r c s)) := by
    unfold childWord
    ipra_congr (pivotDegree (var 0) (var 1) (var 2) (entry (familyAt (var 0) (var 3) (var 2)) (var 4)) : PTm 5)
      with [.eqRefl S, .eqRefl (succ T), cEq.eqSymm, .eqRefl r, .eqRefl (childIndex S r c s)] using [subst_familyAt]
  have deltaEq : Γ ⊢[PRAAx] delta (childIndex S r c t) (childIndex S r c s) ≐ delta t s :=
    .orE (lt_or_eq_of_le hts)
      ((delta_of_ne _ _ (ne_of_lt _ _ (member_child_lt S r c t s hc.wk ht.wk hs.wk same.wk Prf.hyp0))).eqTrans
        (delta_of_ne _ _ (ne_of_lt _ _ Prf.hyp0)).eqSymm)
      ((delta_of_eq _ _ (child_index_congr S r c Prf.hyp0)).eqTrans (delta_of_eq _ _ Prf.hyp0).eqSymm)
  exact (prefix_coefficient_columns _ _ colEq.eqSymm degree).eqTrans (shift.eqTrans
    ((prefix_coefficient_columns _ _ colEq degreeChild).eqTrans (ih.eqTrans deltaEq)))

private theorem next_pivot (S T r c t s : PTm n) (prev : Γ ⊢[PRAAx] pivotTableLaw S T r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (radix : Γ ⊢[PRAAx] le (heightTotal S c) T)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c))) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] memberCoefficient S T c (entry (familyAt S (succ r) c) t)
      (pivotDegree S (succ T) c (entry (familyAt S (succ r) c) s)) ≐ delta t s :=
  let ht := lt_of_le_of_lt hts hs
  .orE (lt_or_eq_of_le (member_branch_le S r c t s hc ht hs hts))
    (earlier_branch_pivot S T r c t s prev.wk hc.wk radix.wk ht.wk hs.wk Prf.hyp0)
    (same_branch_pivot S T r c t s prev.wk hc.wk radix.wk ht.wk hs.wk hts.wk Prf.hyp0)

private theorem next_table (S T r : PTm n) (prev : Γ ⊢[PRAAx] pivotTableLaw S T r) :
    Γ ⊢[PRAAx] pivotTableLaw S T (succ r) := by
  unfold pivotTableLaw pivotCellLaw pivotRowLaw
  ipra_enter [hc, radix, hs, ht] with [prev] using [subst_familyAt]
  exact next_pivot _ _ _ (var 2) (var 0) (var 1) prev hc radix hs (Order.le_of_lt_succ ht)

/-! ## The induction -/

/-- In every cell of the family table whose height total is at most `T`, the filling polynomial of
a member, at the radix `succ T`, has the coefficient `delta t s` at the pivot degree of every
member `s` from itself on: for an arbitrary packed shape, radix parameter and row count. -/
theorem pivot_table (S T q : PTm n) : Γ ⊢[PRAAx] pivotTableLaw S T q := by
  have all : Γ ⊢[PRAAx] .all (pivotTableLaw (Syn.shift S) (Syn.shift T) (var 0)) :=
    induction_of_formula (tableSyntax (Syn.shift S) (Syn.shift T) (var 0))
      (P := pivotTableLaw (Syn.shift S) (Syn.shift T) (var 0)) rfl
      (by simpa [Syn.inst_zero, Syn.subst_inst_shift] using seed_table (Γ := Γ) S T)
      (by
        simpa [Syn.repl_zero, subst_repl_shift] using
          next_table (Syn.shift S) (Syn.shift T) (var 0) Prf.hyp0)
  ipra_elim all at q

/-- The same statement at a cell and two member indices `t ≤ s`. -/
theorem pivot_cell_at (S T q c t s : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (radix : Γ ⊢[PRAAx] le (heightTotal S c) T) (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c)))
    (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] memberCoefficient S T c (entry (familyAt S q c) t)
      (pivotDegree S (succ T) c (entry (familyAt S q c) s)) ≐ delta t s :=
  pivot_table_at S T q c t s (pivot_table S T q) hc radix hs (Order.lt_succ_of_le hts)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotTriangular
