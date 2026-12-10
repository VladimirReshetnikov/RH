import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotTriangular

/-!
# An interlaced monomial of the weight of a cell is the pivot degree of a member of the family

Notation as in `SourceCoefficientReductionUniqueChain`. For a degree `e` let

* `rowDegree b L a e = Σ_{k < L} dg b (pairT a k) e · b ^ pairT a k` be the part of the monomial in the row `a`, and
* `lowDegree b L u e = Σ_{a < u} rowDegree b L a e` the part in the rows below `u`.

`memberAt S b c u x` is the bounded existence statement: the family `familyAt S u c` has a member whose pivot degree
in the cell `c` is `x`.

Proved, for arbitrary terms in an arbitrary context:

* `top_prefix_row`: the top exponent `topPrefix` of the word of the row `u` is `rowDegree b L u e`, for a word of the
  digits of the row that is an interlacing word of the profile;
* `interlaced_member`: if the cell `c` is in the table, its weights are the multiplicities of the rows below `Q` of the
  monomial of degree `e` (`weightsMatch`), the monomial is interlaced and all colours are below `M`, then
  `memberAt S b c Q (lowDegree b L Q e)`: the part of the monomial in the rows below `Q` is the pivot degree of a member
  of the family of the cell `(Q, c)`.

The proof is an induction on the row count `u` for the statement `memberAt` at the cell `chainCell u` of the chain.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMember

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr flattenedPrefix)
open LeanProofs.IPRA.Foundations.SequenceFlattenInverse (flatten_address_iff)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotMember
  (pivotDegree branchIndex childIndex childCell memberWord childWord pivot_degree_border)
open SourceCoefficientReductionPivotBranchOrder (digitsCapped)
open SourceCoefficientReductionPivotPrefix (topPrefix topBody top_body_at)
open SourceCoefficientReductionUniqueChain
open SourceCoefficientReductionUniqueColumnSums
open TerminalBorderingColumns (columnCount heightBound input_column_count input_height_bound)
open TerminalInterlacingWords
  (interlacingFormula interlacingWords interlacingPosition listed_interlacing wordBound)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyStage (borderedBlocks bordered_block_at bordered_blocks_length map_border_length)
open TerminalSourceFamilyTable
  (tableSize profile columns columnColours rowColours childAddress horizon familyAt familyTable restoreRows
    childTable child_table_at family_at_succ family_at_zero seed_cell_length)
open TerminalSourceRawBranchLayout (rawBranchWord)

open private flat_pivot from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotTriangular

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The parts of a monomial -/

private def rowPart : PTm 2 :=
  dg (fstT (var 1)) (pairT (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))) *
    pw (fstT (var 1)) (pairT (fstT (sndT (var 1))) (var 0))

/-- The part of the monomial of degree `e` in the row `a` and the columns below `L`. -/
def rowDegree (b L a e : PTm n) : PTm n := ap2 (sumF rowPart) L (pairT b (pairT a e))

ipra_subst rowDegree

theorem row_part_at (b a e k : PTm n) :
    Γ ⊢[PRAAx] inst2 rowPart k (pairT b (pairT a e)) ≐ dg b (pairT a k) e * pw b (pairT a k) := by
  simp only [rowPart, inst2]
  have t := snd_pair (Γ := Γ) b (pairT a e)
  ipra_congr (dg (var 0) (pairT (var 1) (var 3)) (var 2) * pw (var 0) (pairT (var 1) (var 3)) : PTm 4)
    with [fst_pair b (pairT a e), t.fstE, t.sndE, .eqRefl k]

private def lowPart : PTm 2 := rowDegree (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

/-- The part of the monomial of degree `e` in the rows below `u` and the columns below `L`. -/
def lowDegree (b L u e : PTm n) : PTm n := ap2 (sumF lowPart) u (pairT b (pairT L e))

ipra_subst lowDegree

theorem low_part_at (b L e a : PTm n) :
    Γ ⊢[PRAAx] inst2 lowPart a (pairT b (pairT L e)) ≐ rowDegree b L a e := by
  simp only [lowPart, inst2]
  have t := snd_pair (Γ := Γ) b (pairT L e)
  ipra_congr (rowDegree (var 0) (var 1) (var 3) (var 2) : PTm 4)
    with [fst_pair b (pairT L e), t.fstE, t.sndE, .eqRefl a]

theorem low_degree_zero (b L e : PTm n) : Γ ⊢[PRAAx] lowDegree b L zero e ≐ zero := sum_zero _ _

theorem low_degree_succ (b L u e : PTm n) :
    Γ ⊢[PRAAx] lowDegree b L (succ u) e ≐ lowDegree b L u e + rowDegree b L u e :=
  (sum_succ' lowPart u (pairT b (pairT L e))).eqTrans (congrAdd (.eqRefl _) (low_part_at b L e u))

/-! ## The top exponent of the word of a row -/

private def powerBody : PTm 2 := pw (fstT (var 1)) (pairT (sndT (var 1)) (var 0))

private theorem power_body_at (b u I : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody I (pairT b u) ≐ pw b (pairT u I) := by
  simpa [powerBody, inst2] using congrAp2 powF (congrPairT (snd_pair (Γ := Γ) b u) (.eqRefl I)) (fst_pair b u)

/-- The top exponent of the word of the row `u` is the part of the monomial in the row `u`. -/
theorem top_prefix_row (S b u e c : PTm n) (small : Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S))
    (adm : Γ ⊢[PRAAx] interlacingFormula (profile S u c) (rowWord S b u e))
    (bound : Γ ⊢[PRAAx] lt (rowWord S b u e) (wordBound (profile S u c))) :
    Γ ⊢[PRAAx] topPrefix b (profile S u c) (rowWord S b u e) u (columnCount (profile S u c)) ≐
      rowDegree b (horizon S) u e := by
  have shortened : Γ ⊢[PRAAx] topPrefix b (profile S u c) (rowWord S b u e) u (columnCount (profile S u c)) ≐
      shortenedSum powerBody (profile S u c) (rowWord S b u e) (pairT b u) (columnCount (profile S u c)) := by
    unfold topPrefix shortenedSum
    ipra_sum_congr [hj]
    exact (top_body_at _ _ _ _ (var 0)).eqTrans (Prf.eqSymm ((shortened_at powerBody _ _ _ (var 0)).eqTrans
      (congrMul (.eqRefl _) (power_body_at _ _ _))))
  refine shortened.eqTrans ((removed_sum powerBody _ _ _ adm bound).eqTrans
    ((congrAp2 (sumF (digitProductBody powerBody)) (input_height_bound _ _ _ _ _) (.eqRefl _)).eqTrans ?_))
  unfold rowDegree
  ipra_sum_congr [hk] with [small]
  exact (digit_product_at powerBody _ _ _ (var 0)).eqTrans
    ((congrMul (row_word_digit _ _ _ _ _ _ (var 0) small hk) (power_body_at _ _ _)).eqTrans
      (row_part_at _ _ _ (var 0)).eqSymm)

/-! ## Members with a given pivot degree -/

/-- The family of the cell `(u, c)` has a member whose pivot degree is `x`. -/
def memberAt (S b c u x : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (Syn.shift (length (familyAt S u c))) ⋏
    (pivotDegree (Syn.shift S) (Syn.shift b) (Syn.shift c)
        (entry (familyAt (Syn.shift S) (Syn.shift u) (Syn.shift c)) (var 0)) ≐ Syn.shift x))

ipra_subst memberAt [subst_up_shift', subst_familyAt]

theorem member_intro (S b c u x s : PTm n) (hs : Γ ⊢[PRAAx] lt s (length (familyAt S u c)))
    (h : Γ ⊢[PRAAx] pivotDegree S b c (entry (familyAt S u c) s) ≐ x) : Γ ⊢[PRAAx] memberAt S b c u x := by
  unfold memberAt
  exact Prf.exI s (by simpa [subst_familyAt] using Prf.andI hs h)

/-- Use a member with the pivot degree `x`. -/
theorem member_elim (S b c u x : PTm n) {ψ : Fm PTm n} (h : Γ ⊢[PRAAx] memberAt S b c u x)
    (use : Γ ⊢[PRAAx] .all ((lt (var 0) (Syn.shift (length (familyAt S u c))) ⋏
      (pivotDegree (Syn.shift S) (Syn.shift b) (Syn.shift c)
        (entry (familyAt (Syn.shift S) (Syn.shift u) (Syn.shift c)) (var 0)) ≐ Syn.shift x)) ⟶ Fm.shift ψ)) :
    Γ ⊢[PRAAx] ψ :=
  Prf.exE h ((Prf.allOpen use).wk.impE Prf.hyp0)

private theorem member_congr (S b u : PTm n) {c c' x x' : PTm n} (hc : Γ ⊢[PRAAx] c ≐ c') (hx : Γ ⊢[PRAAx] x ≐ x')
    (h : Γ ⊢[PRAAx] memberAt S b c u x) : Γ ⊢[PRAAx] memberAt S b c' u x' := by
  ipra_eqSubsts (memberAt (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    with [.eqRefl S, .eqRefl b, hc, .eqRefl u, hx] from h

/-! ## Bordering a member -/

section Border

variable (S b u c w s : PTm n)

private theorem address_congr {v v' : PTm n} (h : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] childAddress (profile S u c) v ≐ childAddress (profile S u c) v' := by
  ipra_congr (childAddress (var 0) (var 1) : PTm 2) with [.eqRefl (profile S u c), h]

/-- If `w` is an interlacing word of the profile of the cell `c` at the row `u` and the family of the child cell has a
member `s`, the family of the cell `(u + 1, c)` has a member whose pivot degree is the pivot degree of the child plus
the top exponent of `w`. -/
theorem bordered_member (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (adm : Γ ⊢[PRAAx] interlacingFormula (profile S u c) w) (bound : Γ ⊢[PRAAx] lt w (wordBound (profile S u c)))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S u (childAddress (profile S u c) w)))) :
    Γ ⊢[PRAAx] memberAt S b c (succ u)
      (pivotDegree S b (childAddress (profile S u c) w)
          (entry (familyAt S u (childAddress (profile S u c) w)) s) +
        topPrefix b (profile S u c) w u (columnCount (profile S u c))) := by
  let p := profile S u c
  let outer := borderedBlocks p (restoreRows S u) (childTable (familyTable S u) p)
  have listed := listed_interlacing p w bound adm
  have child := (child_table_at (familyTable S u) p _ listed.andE₁).eqTrans
    (entry_congr (.eqRefl _) (address_congr S u c listed.andE₂))
  have block := (congrFst (bordered_block_at p (restoreRows S u) _ _ listed.andE₁)).eqTrans
    ((map_border_length _ _ _ _).eqTrans (congrFst child))
  have address := (flatten_address_iff outer (flattenedPrefix outer (interlacingPosition p w) + s) _ s).iffMpr
    (.andI (lt_congr (.eqRefl _) (bordered_blocks_length p (restoreRows S u) _).eqSymm listed.andE₁)
      (.andI (lt_congr (.eqRefl _) block.eqSymm hs) (.eqRefl _)))
  let t := flattenedPrefix outer (interlacingPosition p w) + s
  have ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ u) c)) :=
    lt_congr (.eqRefl _) (congrFst (family_at_succ S u c hc)).eqSymm address.andE₁
  have offset : Γ ⊢[PRAAx] childIndex S u c t ≐ s := address.andE₂.andE₂.eqSymm
  have word : Γ ⊢[PRAAx] rawBranchWord S u c t ≐ w :=
    (entry_congr (.eqRefl (interlacingWords p)) address.andE₂.andE₁.eqSymm).eqTrans listed.andE₂
  have cell : Γ ⊢[PRAAx] childCell S u c t ≐ childAddress p w := address_congr S u c word
  refine member_intro S b c (succ u) _ t ht ((pivot_degree_border S b u c t hc ht).eqTrans (congrAdd ?_ ?_))
  · ipra_congr (pivotDegree (var 0) (var 1) (var 2) (entry (familyAt (var 0) (var 3) (var 2)) (var 4)) : PTm 5)
      with [.eqRefl S, .eqRefl b, cell, .eqRefl u, offset] using [subst_familyAt, childWord]
  · ipra_congr (topPrefix (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl b, .eqRefl p, word, .eqRefl u, .eqRefl (columnCount p)]

/-- The same statement for a child member that is given by its pivot degree `x`. -/
theorem bordered_member_of (x : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (adm : Γ ⊢[PRAAx] interlacingFormula (profile S u c) w) (bound : Γ ⊢[PRAAx] lt w (wordBound (profile S u c)))
    (h : Γ ⊢[PRAAx] memberAt S b (childAddress (profile S u c) w) u x) :
    Γ ⊢[PRAAx] memberAt S b c (succ u) (x + topPrefix b (profile S u c) w u (columnCount (profile S u c))) := by
  have limits : Γ ⊢[PRAAx] digitsCapped (profile S u c) w := adm
  refine member_elim S b _ u x h ?_
  ipra_enter [pick] with [hc, limits, bound] using [subst_familyAt]
  exact member_congr _ _ _ (.eqRefl _) (congrAdd pick.andE₂ (.eqRefl _))
    (bordered_member _ _ _ _ _ (var 0) hc limits bound pick.andE₁)

end Border

/-! ## The induction on the row count -/

section Induction

variable (S b Q e c : PTm n)

/-- At the row count `u ≤ Q` the part of the monomial in the rows below `u` is the pivot degree of a member of the
family of the cell `chainCell u`. -/
def memberLaw (u : PTm n) : Fm PTm n :=
  le u Q ⟶ memberAt S b (chainCell S b Q e c u) u (lowDegree b (horizon S) u e)

ipra_subst memberLaw

private def memberSyntax (u : PTm n) : BFm n :=
  .imp (.le u Q) (.ex (length (familyAt S u (chainCell S b Q e c u)))
    (.eq (pivotDegree (Syn.shift S) (Syn.shift b) (Syn.shift (chainCell S b Q e c u))
        (entry (familyAt (Syn.shift S) (Syn.shift u) (Syn.shift (chainCell S b Q e c u))) (var 0)))
      (Syn.shift (lowDegree b (horizon S) u e))))

/-- Every monomial that is interlaced and has the weight of the cell `c` is, in the rows below `Q`, the pivot degree of a
member of the family of the cell `(Q, c)`. -/
theorem interlaced_member (M : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (weights : Γ ⊢[PRAAx] weightsMatch S c b Q e M) (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e)
    (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (columnBound : Γ ⊢[PRAAx] coloursBelow (columnColours S) (columns S) M) :
    Γ ⊢[PRAAx] memberAt S b c Q (lowDegree b (horizon S) Q e) := by
  let P : Fm PTm (n + 1) := memberLaw (Syn.shift S) (Syn.shift b) (Syn.shift Q) (Syn.shift e) (Syn.shift c) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    have bottom := chain_bottom S b Q e c M hc weights inter colours columnBound
    have hc0 := (chain_weights S b Q e c M zero hc weights inter colours (zero_le Q)).andE₁
    simpa [P, Syn.inst_zero, Syn.subst_inst_shift] using .impI (Prf.wk (member_intro S b _ zero _ zero
      (lt_congr (.eqRefl _) ((congrFst (family_at_zero S _ hc0)).eqTrans
        ((seed_cell_length S _).eqTrans (eqb_of_eq bottom))).eqSymm (le_refl one))
      ((flat_pivot S b _ _ bottom).eqTrans (low_degree_zero b (horizon S) e).eqSymm)))
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_memberLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [hc, weights, inter, colours]
    unfold memberLaw
    ipra_enter [hu] with [hc, weights, inter, colours, ih]
    have cw := chain_word _ _ _ _ _ _ (var 0) hc weights inter colours hu
    have prev := member_congr _ _ (var 0) (chain_cell_step _ _ _ _ _ (var 0) hu) (.eqRefl _)
      (Prf.impE ih (le_of_lt hu))
    exact member_congr _ _ (succ (var 0)) (.eqRefl _)
      ((congrAdd (.eqRefl _) (top_prefix_row _ _ _ _ _ cw.andE₁ cw.andE₂.andE₁ cw.andE₂.andE₂)).eqTrans
        (low_degree_succ _ (horizon _) (var 0) _).eqSymm)
      (bordered_member_of _ _ (var 0) _ _ _ (chain_weights _ _ _ _ _ _ (succ (var 0)) hc weights inter colours hu).andE₁
        cw.andE₂.andE₁ cw.andE₂.andE₂ prev)
  have all : Γ ⊢[PRAAx] .all P :=
    induction_of_formula (memberSyntax (Syn.shift S) (Syn.shift b) (Syn.shift Q) (Syn.shift e) (Syn.shift c) (var 0))
      (P := P) rfl h0 (step1_of_all step)
  have top : Γ ⊢[PRAAx] memberLaw S b Q e c Q := by
    simpa [P, Syn.inst_zero, Syn.subst_inst_shift] using all.allE Q
  exact member_congr S b Q (chain_cell_top S b Q e c) (.eqRefl _) (Prf.impE top (le_refl Q))

end Induction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMember
