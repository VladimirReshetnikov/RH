import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueColumnSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeight

/-!
# The chain of cells of a monomial

Fix a packed shape `S` with the height bound `L = horizon S`, a radix `b`, a row count `Q`, a cell `c` of the family
table and a degree `e`.

* `rowWord S b u e` is the word whose digits, at the radix of the interlacing words, are the digits
  `dg b (pairT u k) e`, `k < L`, of the row `u` of the monomial of degree `e`.
* `chainCell S b Q e c u` is the cell at the row count `u` of the chain that starts with `c` at the row count `Q` and
  replaces the cell at `u + 1` by the child cell of the word `rowWord S b u e`. It is a primitive recursion in `Q - u`.

Conditions, all bounded formulas:

* `weightsMatch S c b u e M`: for all colours `τ < M` and all `k ≤ L` the weight `tableWeight S c τ k` of the cell is the
  multiplicity `Σ_{a < u, Rc[a] = τ} dg b (pairT a k) e` of the rows below `u` of the monomial;
* `interlaced b Rc Q L e`: for all `u < Q` and `k < L`, with `τ = Rc[u]`,
  `dg b (pairT u k) e + Σ_{a ≤ u, Rc[a] = τ} dg b (pairT a (k + 1)) e ≤ Σ_{a ≤ u, Rc[a] = τ} dg b (pairT a k) e`;
* `coloursBelow Rc Q M`: the entries of `Rc` below `Q` are below `M`.

Proved, for arbitrary terms in an arbitrary context: if the weights match at `(Q, c)`, the monomial is interlaced and
the row colours are below `M`, then at every row count `u ≤ Q` the cell `chainCell u` is in the table and its weights
match at `u` (`chain_weights`), and for `u < Q` the word `rowWord S b u e` is an interlacing word of the profile of the
cell `chainCell (u + 1)` with the digits of the row `u` (`chain_word`). If the colours of the columns are below `M`, the
cell `chainCell 0` is the cell zero (`chain_bottom`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueChain

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotBranchOrder (digitsCapped)
open SourceCoefficientReductionUniqueColumnSums
open SourceCoefficientReductionUniqueWeight (digitBody digitData digit_body_at colourDigits subst_colourDigits)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightBound subst_heightBound exponentRadix exponentDigit subst_exponentDigit
    heightHit heightCount subst_heightCount height_count_zero height_count_succ input_column_count input_height_bound)
open TerminalInterlacingWords (interlacingFormula wordBound)
open TerminalSourceFamilyTable
  (tableSize subst_tableSize profile subst_profile columns subst_columns columnColours subst_columnColours rowColours
    subst_rowColours childAddress subst_childAddress horizon subst_horizon)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceHeightWords
  (heightRadix heightWord subst_heightWord boundedHeights decodedHeights decoded_height_at height_decode_pack
    height_word_bound)

open private height_hit_le_one from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotBranchOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The word of a row -/

private def rowEntry : PTm 2 := dg (fstT (var 1)) (pairT (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

/-- The list of the digits of the row `u` in the columns below `L`. -/
def rowDigits (b L u e : PTm n) : PTm n := sequence rowEntry L (pairT b (pairT u e))

ipra_subst rowDigits [subst_sequence, subst_pairT]

theorem row_digits_at (b L u e k : PTm n) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] entry (rowDigits b L u e) k ≐ dg b (pairT u k) e := by
  refine (sequence_decode rowEntry hk (x := pairT b (pairT u e))).eqTrans ?_
  simp only [rowEntry, inst2, dg, pw, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) b (pairT u e)
  ipra_congr (dg (var 0) (pairT (var 1) (var 3)) (var 2) : PTm 4)
    with [fst_pair b (pairT u e), t.fstE, t.sndE, .eqRefl k] using [dg, pw, subst_ap2, subst_pairT]

/-- The word of the digits of the row `u`, at the radix `columns S + 2`. -/
def rowWord (S b u e : PTm n) : PTm n := heightWord (succ (columns S)) (horizon S) (rowDigits b (horizon S) u e)

ipra_subst rowWord [subst_heightWord, subst_columns, subst_horizon, subst_rowDigits, ConciseIPRA.PTm.subst_succ]

/-- The digits of the row `u` in the columns below `L` are at most `N`. -/
def rowSmall (b L u e N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    le (dg (Syn.shift b) (pairT (Syn.shift u) (var 0)) (Syn.shift e)) (Syn.shift N))

ipra_subst rowSmall [subst_up_shift', subst_lt, subst_le, dg, pw, subst_ap2, subst_pairT]

theorem row_small_at (b L u e N k : PTm n) (h : Γ ⊢[PRAAx] rowSmall b L u e N) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] le (dg b (pairT u k) e) N := by
  ipra_elim h at k with [hk] using [rowSmall, subst_le, dg, pw, subst_ap2, subst_pairT]

private theorem row_bounded (S b u e : PTm n) (small : Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S)) :
    Γ ⊢[PRAAx] boundedHeights (succ (columns S)) (horizon S) (rowDigits b (horizon S) u e) := by
  unfold boundedHeights
  ipra_enter [hk] with [small] using [subst_rowSmall, subst_horizon, subst_columns, subst_rowDigits,
    ConciseIPRA.PTm.subst_succ]
  exact lt_congr (row_digits_at _ _ _ _ (var 0) hk).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (le_trans (row_small_at _ _ _ _ _ (var 0) small hk) (le_succ_self _)))

private theorem radix_eq (S r c : PTm n) :
    Γ ⊢[PRAAx] heightRadix (succ (columns S)) ≐ exponentRadix (profile S r c) :=
  congrSucc (congrSucc (input_column_count _ _ _ _ _).eqSymm)

/-- The word of the row `u` is below the word bound of every profile. -/
theorem row_word_bound (S b u e r c : PTm n) (small : Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S)) :
    Γ ⊢[PRAAx] lt (rowWord S b u e) (wordBound (profile S r c)) :=
  lt_congr (.eqRefl _) (congrAp2 powF (input_height_bound _ _ _ _ _).eqSymm (radix_eq S r c))
    (height_word_bound (succ (columns S)) (horizon S) _ (row_bounded S b u e small))

/-- The digits of the word of the row `u` are the digits of the row. -/
theorem row_word_digit (S b u e r c k : PTm n) (small : Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S))
    (hk : Γ ⊢[PRAAx] lt k (horizon S)) :
    Γ ⊢[PRAAx] exponentDigit (profile S r c) (rowWord S b u e) k ≐ dg b (pairT u k) e := by
  have read := (decoded_height_at (succ (columns S)) (horizon S) (rowWord S b u e) k hk).eqSymm.eqTrans
    ((height_decode_pack (succ (columns S)) (horizon S) _ k (row_bounded S b u e small) hk).eqTrans
      (row_digits_at b (horizon S) u e k hk))
  refine Prf.eqTrans ?_ read
  have same := (radix_eq (Γ := Γ) S r c).eqSymm
  show Γ ⊢[PRAAx] digit (exponentRadix (profile S r c)) (rowWord S b u e) k ≐ _
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [same, .eqRefl (rowWord S b u e), .eqRefl k]
    using [subst_digit]

/-! ## The chain -/

private def field (x : PTm n) : Fin 5 → PTm n := pairVectorField 4 x

@[simp] private theorem subst_field {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (j : Fin 5) :
    Syn.subst σ (field x j) = field (Syn.subst σ x) j := subst_pairVectorField σ 4 x j

/-- The data of the chain. -/
def chainData (S b Q e c : PTm n) : PTm n := pairT S (pairT b (pairT Q (pairT e c)))

ipra_subst chainData [subst_pairT]

private theorem field_at (S b Q e c : PTm n) (j : Fin 5) :
    Γ ⊢[PRAAx] field (chainData S b Q e c) j ≐ ![S, b, Q, e, c] j :=
  pairVectorField_eq 4 ![S, b, Q, e, c] (.eqRefl _) j

/-- The child cell of the cell `c` for the word of the row `u`. -/
def nextCell (S b e u c : PTm n) : PTm n := childAddress (profile S u c) (rowWord S b u e)

ipra_subst nextCell [subst_childAddress, subst_profile, subst_rowWord]

private theorem next_cell_congr_all {S S' b b' e e' u u' c c' : PTm n} (hS : Γ ⊢[PRAAx] S ≐ S')
    (hb : Γ ⊢[PRAAx] b ≐ b') (he : Γ ⊢[PRAAx] e ≐ e') (hu : Γ ⊢[PRAAx] u ≐ u') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] nextCell S b e u c ≐ nextCell S' b' e' u' c' := by
  ipra_congr (nextCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hS, hb, he, hu, hc]
    using [subst_nextCell]

theorem next_cell_congr (S b e : PTm n) {u u' c c' : PTm n} (hu : Γ ⊢[PRAAx] u ≐ u') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] nextCell S b e u c ≐ nextCell S b e u' c' := by
  ipra_congr (nextCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl S, .eqRefl b, .eqRefl e, hu, hc] using [subst_nextCell]

private def chainStep : PTm 3 :=
  nextCell (field (var 2) 0) (field (var 2) 1) (field (var 2) 3) (monus (field (var 2) 2) (succ (var 0))) (var 1)

private def chainRec : PR 2 := rec2 (field (var 0) 4) chainStep

/-- The cell after `v` steps of the chain from the cell `c` at the row count `Q`. -/
def cellChain (S b Q e c v : PTm n) : PTm n := ap2 chainRec v (chainData S b Q e c)

ipra_subst cellChain [subst_ap2, subst_chainData]

theorem cell_chain_zero (S b Q e c : PTm n) : Γ ⊢[PRAAx] cellChain S b Q e c zero ≐ c := by
  refine (rec2_zero (field (var 0) 4) chainStep _).eqTrans ?_
  simp only [subst_field, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at S b Q e c 4

theorem cell_chain_succ (S b Q e c v : PTm n) :
    Γ ⊢[PRAAx] cellChain S b Q e c (succ v) ≐ nextCell S b e (monus Q (succ v)) (cellChain S b Q e c v) := by
  refine (rec2_succ (field (var 0) 4) chainStep v _).eqTrans ?_
  simp only [chainStep, subst_nextCell, subst_field, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have f (j : Fin 5) := field_at (Γ := Γ) S b Q e c j
  exact next_cell_congr_all (f 0) (f 1) (f 3) (congrMonus (f 2) (.eqRefl _)) (.eqRefl (cellChain S b Q e c v))

/-- The cell of the chain at the row count `u`. -/
def chainCell (S b Q e c u : PTm n) : PTm n := cellChain S b Q e c (monus Q u)

ipra_subst chainCell [subst_cellChain, PTm.subst_monus]

private theorem cell_chain_index (S b Q e c : PTm n) {v v' : PTm n} (h : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] cellChain S b Q e c v ≐ cellChain S b Q e c v' := congrAp2 chainRec h (.eqRefl _)

theorem chain_cell_top (S b Q e c : PTm n) : Γ ⊢[PRAAx] chainCell S b Q e c Q ≐ c :=
  (cell_chain_index S b Q e c (monus_self Q)).eqTrans (cell_chain_zero S b Q e c)

theorem chain_cell_step (S b Q e c u : PTm n) (hu : Γ ⊢[PRAAx] lt u Q) :
    Γ ⊢[PRAAx] chainCell S b Q e c u ≐ nextCell S b e u (chainCell S b Q e c (succ u)) := by
  have index := Common.monus_succ_of_lt hu
  exact (cell_chain_index S b Q e c index).eqTrans
    ((cell_chain_succ S b Q e c (monus Q (succ u))).eqTrans
      (next_cell_congr S b e ((congrMonus (.eqRefl Q) index.eqSymm).eqTrans (Common.monus_monus_of_le (le_of_lt hu)))
        (.eqRefl _)))

/-! ## The conditions -/

/-- For all colours `τ < M` and all `k ≤ horizon S` the weight of the cell `c` is the multiplicity of the rows below `u`
of the monomial of degree `e`. -/
def weightsMatch (S c b u e M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift (succ (horizon S)))) ⟶
    tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift c)) (Syn.shift (var 0)) (var 0) ≐
      colourDigits (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift (rowColours S))) (Syn.shift (var 0)) (var 0)
        (Syn.shift (Syn.shift u)) (Syn.shift (Syn.shift e))))

ipra_subst weightsMatch [subst_up_shift', subst_lt, subst_horizon, subst_tableWeight, subst_colourDigits,
  subst_rowColours, ConciseIPRA.PTm.subst_succ]

theorem weights_match_at (S c b u e M τ k : PTm n) (h : Γ ⊢[PRAAx] weightsMatch S c b u e M)
    (hτ : Γ ⊢[PRAAx] lt τ M) (hk : Γ ⊢[PRAAx] lt k (succ (horizon S))) :
    Γ ⊢[PRAAx] tableWeight S c τ k ≐ colourDigits b (rowColours S) τ k u e := by
  have row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (horizon S))) ⟶
      tableWeight (Syn.shift S) (Syn.shift c) (Syn.shift τ) (var 0) ≐
        colourDigits (Syn.shift b) (Syn.shift (rowColours S)) (Syn.shift τ) (var 0) (Syn.shift u) (Syn.shift e)) := by
    ipra_elim h at τ with [hτ] using [weightsMatch, subst_up_shift', subst_lt, subst_tableWeight, subst_colourDigits]
  ipra_elim row at k with [hk] using [subst_tableWeight, subst_colourDigits]

/-- The interlacing condition for the row `u`. -/
def interlacedRow (b Rc L e u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    le (dg (Syn.shift b) (pairT (Syn.shift u) (var 0)) (Syn.shift e) +
        colourDigits (Syn.shift b) (Syn.shift Rc) (entry (Syn.shift Rc) (Syn.shift u)) (succ (var 0))
          (succ (Syn.shift u)) (Syn.shift e))
      (colourDigits (Syn.shift b) (Syn.shift Rc) (entry (Syn.shift Rc) (Syn.shift u)) (var 0) (succ (Syn.shift u))
        (Syn.shift e)))

/-- The interlacing condition for all rows below `Q`. -/
def interlaced (b Rc Q L e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    interlacedRow (Syn.shift b) (Syn.shift Rc) (Syn.shift L) (Syn.shift e) (var 0))

ipra_subst interlacedRow [subst_up_shift', subst_lt, subst_le, PTm.subst_add, subst_colourDigits, subst_entry, dg, pw,
  subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]
ipra_subst interlaced [subst_up_shift', subst_lt, subst_interlacedRow]

theorem interlaced_at (b Rc Q L e u k : PTm n) (h : Γ ⊢[PRAAx] interlaced b Rc Q L e) (hu : Γ ⊢[PRAAx] lt u Q)
    (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] le (dg b (pairT u k) e + colourDigits b Rc (entry Rc u) (succ k) (succ u) e)
      (colourDigits b Rc (entry Rc u) k (succ u) e) := by
  have row : Γ ⊢[PRAAx] interlacedRow b Rc L e u := by
    ipra_elim h at u with [hu] using [interlaced, subst_interlacedRow]
  ipra_elim row at k with [hk] using [interlacedRow, subst_le, PTm.subst_add, subst_colourDigits, subst_entry, dg, pw,
    subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]

/-- The entries of `Rc` below `Q` are below `M`. -/
def coloursBelow (Rc Q M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶ lt (entry (Syn.shift Rc) (var 0)) (Syn.shift M))

ipra_subst coloursBelow [subst_up_shift', subst_lt, subst_entry]

theorem colours_below_at (Rc Q M u : PTm n) (h : Γ ⊢[PRAAx] coloursBelow Rc Q M) (hu : Γ ⊢[PRAAx] lt u Q) :
    Γ ⊢[PRAAx] lt (entry Rc u) M := by
  ipra_elim h at u with [hu] using [coloursBelow, subst_lt, subst_entry]

/-! ## One step of the chain -/

theorem height_count_le (p h J : PTm n) : Γ ⊢[PRAAx] le (heightCount p h J) J := by
  ipra_qfind_at J with (le (heightCount (Syn.shift p) (Syn.shift h) (var 0)) (var 0)) (le_QF _ _)
    [subst_le, subst_heightCount]
  · exact le_congr (height_count_zero p h).eqSymm (.eqRefl _) (le_refl zero)
  · ipra_step [ih]
    exact le_congr (height_count_succ _ _ _).eqSymm (succ_eq_add_one _).eqSymm
      (Common.add_le_add ih (height_hit_le_one _ _ _))

theorem colour_digits_succ (b Rc τ k u e : PTm n) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k (succ u) e ≐
      colourDigits b Rc τ k u e + eqb (entry Rc u) τ * dg b (pairT u k) e :=
  (sum_succ' digitBody u (digitData b Rc τ k e)).eqTrans (congrAdd (.eqRefl _) (digit_body_at b Rc τ k e u))

section Step

variable (S b Q e M u c : PTm n)

/-- A digit of the row `u` is at most the number of columns of its colour and the height `k + 1`. -/
private theorem digit_count (k : PTm n) (weights : Γ ⊢[PRAAx] weightsMatch S c b (succ u) e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (hu : Γ ⊢[PRAAx] lt u Q) (hk : Γ ⊢[PRAAx] lt k (horizon S)) :
    Γ ⊢[PRAAx] le (dg b (pairT u k) e)
      (heightCount (profile S u c) (succ k) (columnCount (profile S u c))) := by
  have hτ := colours_below_at (rowColours S) Q M u colours hu
  have w0 := weights_match_at S c b (succ u) e M (entry (rowColours S) u) k weights hτ
    (Order.lt_succ_of_le (le_of_lt hk))
  have w1 := weights_match_at S c b (succ u) e M (entry (rowColours S) u) (succ k) weights hτ (Order.lt_succ_of_le hk)
  have count := table_weight_count (Γ := Γ) S u c k
  have bound := interlaced_at b (rowColours S) Q (horizon S) e u k inter hu hk
  refine le_of_add_le_add_right (c := colourDigits b (rowColours S) (entry (rowColours S) u) (succ k) (succ u) e) ?_
  exact le_trans bound (le_congr (w0.eqSymm.eqTrans (count.eqTrans (congrAdd (.eqRefl _) w1))).eqSymm (.eqRefl _)
    (le_refl _))

/-- The digits of the row `u` are at most the number of columns. -/
theorem row_small (weights : Γ ⊢[PRAAx] weightsMatch S c b (succ u) e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (hu : Γ ⊢[PRAAx] lt u Q) : Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S) := by
  unfold rowSmall
  ipra_enter [hk] with [weights, inter, colours, hu] using [subst_weightsMatch, subst_interlaced, subst_coloursBelow,
    subst_rowColours, subst_horizon, subst_columns, subst_lt, ConciseIPRA.PTm.subst_succ]
  exact le_trans (digit_count _ _ _ _ _ _ _ (var 0) weights inter colours hu hk)
    (le_congr (.eqRefl _) (input_column_count _ _ _ _ _) (height_count_le _ _ _))

/-- The word of the row `u` is an interlacing word of the profile of the cell at `u + 1`. -/
theorem row_word_interlacing (weights : Γ ⊢[PRAAx] weightsMatch S c b (succ u) e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (hu : Γ ⊢[PRAAx] lt u Q) : Γ ⊢[PRAAx] interlacingFormula (profile S u c) (rowWord S b u e) := by
  have small := row_small S b Q e M u c weights inter colours hu
  have limits : Γ ⊢[PRAAx] digitsCapped (profile S u c) (rowWord S b u e) := by
    unfold digitsCapped
    ipra_enter [hk] with [weights, inter, colours, hu, small] using [subst_weightsMatch, subst_interlaced,
      subst_coloursBelow, subst_rowSmall, subst_rowColours, subst_horizon, subst_columns, subst_lt,
      subst_profile, subst_rowWord, subst_heightBound, subst_columnCount, ConciseIPRA.PTm.subst_succ]
    have hk' := lt_congr (.eqRefl (var 0)) (input_height_bound _ _ _ _ _) hk
    exact le_congr (row_word_digit _ _ _ _ _ _ (var 0) small hk').eqSymm (.eqRefl _)
      (digit_count _ _ _ _ _ _ _ (var 0) weights inter colours hu hk')
  exact limits

private theorem next_weight (τ k : PTm n) (weights : Γ ⊢[PRAAx] weightsMatch S c b (succ u) e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (hu : Γ ⊢[PRAAx] lt u Q) (hτ : Γ ⊢[PRAAx] lt τ M) (hk : Γ ⊢[PRAAx] lt k (succ (horizon S))) :
    Γ ⊢[PRAAx] tableWeight S (nextCell S b e u c) τ k ≐ colourDigits b (rowColours S) τ k u e := by
  have old := weights_match_at S c b (succ u) e M τ k weights hτ hk
  have split := colour_digits_succ (Γ := Γ) b (rowColours S) τ k u e
  refine .orE (lt_or_le k (horizon S)) ?_ ?_
  · have low : lt k (horizon S) :: Γ ⊢[PRAAx] lt k (horizon S) := Prf.hyp0
    have small := (row_small S b Q e M u c weights inter colours hu).wk (ψ := lt k (horizon S))
    have child := table_weight_child S u c (rowWord S b u e) τ k
      (row_word_interlacing S b Q e M u c weights inter colours hu).wk (row_word_bound S b u e u c small)
      (lt_congr (.eqRefl k) (input_height_bound _ _ _ _ _).eqSymm low)
    have digit := congrMul (Prf.eqRefl (Ax := PRAAx) (eqb (entry (rowColours S) u) τ))
      (row_word_digit S b u e u c k small low)
    refine add_right_cancel (c := eqb (entry (rowColours S) u) τ * dg b (pairT u k) e) ?_
    exact (congrAdd (.eqRefl _) digit.eqSymm).eqTrans (child.eqSymm.eqTrans (old.wk.eqTrans split.wk))
  · have high : le (horizon S) k :: Γ ⊢[PRAAx] le (horizon S) k := Prf.hyp0
    have none := (split.wk.eqSymm.eqTrans old.wk.eqSymm).eqTrans (table_weight_high S c τ k high)
    exact (table_weight_high S _ τ k high).eqTrans (Common.add_eq_zero_left none).eqSymm

/-- If the weights match at the row count `u + 1`, the weights of the child cell match at `u`. -/
theorem next_weights (weights : Γ ⊢[PRAAx] weightsMatch S c b (succ u) e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (hu : Γ ⊢[PRAAx] lt u Q) : Γ ⊢[PRAAx] weightsMatch S (nextCell S b e u c) b u e M := by
  show Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift (succ (horizon S)))) ⟶ _))
  ipra_enter [hτ, hk] with [weights, inter, colours, hu] using [subst_weightsMatch, subst_interlaced,
    subst_coloursBelow, subst_rowColours, subst_horizon, subst_nextCell, subst_lt, ConciseIPRA.PTm.subst_succ]
  exact next_weight _ _ _ _ _ _ _ (var 1) (var 0) weights inter colours hu hτ hk

end Step

/-! ## The induction along the chain -/

/-- After `v ≤ Q` steps the cell is in the table and its weights match at the row count `Q - v`. -/
def chainLaw (S b Q e c M v : PTm n) : Fm PTm n :=
  le v Q ⟶ (lt (cellChain S b Q e c v) (tableSize S) ⋏ weightsMatch S (cellChain S b Q e c v) b (monus Q v) e M)

ipra_subst chainLaw [subst_le, subst_lt, subst_cellChain, subst_tableSize, subst_weightsMatch, PTm.subst_monus]

private def chainSyntax (S b Q e c M v : PTm n) : BFm n :=
  .imp (.le v Q) (.and (.lt (cellChain S b Q e c v) (tableSize S))
    (.all M (.all (Syn.shift (succ (horizon S)))
      (.eq (tableWeight (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift (cellChain S b Q e c v))) (Syn.shift (var 0))
          (var 0))
        (colourDigits (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift (rowColours S))) (Syn.shift (var 0)) (var 0)
          (Syn.shift (Syn.shift (monus Q v))) (Syn.shift (Syn.shift e)))))))

private theorem chain_formula (S b Q e c M v : PTm n) :
    formula (chainSyntax S b Q e c M v) = chainLaw S b Q e c M v := rfl

private theorem weights_congr (S b e M : PTm n) {c c' u u' : PTm n} (hc : Γ ⊢[PRAAx] c ≐ c') (hu : Γ ⊢[PRAAx] u ≐ u')
    (h : Γ ⊢[PRAAx] weightsMatch S c b u e M) : Γ ⊢[PRAAx] weightsMatch S c' b u' e M := by
  ipra_eqSubsts (weightsMatch (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6)
    with [.eqRefl S, hc, .eqRefl b, hu, .eqRefl e, .eqRefl M] from h using [subst_weightsMatch]

private theorem chain_zero (S b Q e c M : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (weights : Γ ⊢[PRAAx] weightsMatch S c b Q e M) : Γ ⊢[PRAAx] chainLaw S b Q e c M zero :=
  .impI (Prf.wk (.andI (lt_congr (cell_chain_zero S b Q e c).eqSymm (.eqRefl _) hc)
    (weights_congr S b e M (cell_chain_zero S b Q e c).eqSymm (monus_zero Q).eqSymm weights)))

private theorem chain_succ (S b Q e c M v : PTm n)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e) (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)
    (ih : Γ ⊢[PRAAx] chainLaw S b Q e c M v) : Γ ⊢[PRAAx] chainLaw S b Q e c M (succ v) := by
  refine .impI ?_
  have hv : le (succ v) Q :: Γ ⊢[PRAAx] lt v Q := Prf.hyp0
  have prev := Prf.impE ih.wk (le_of_lt hv)
  have index := Common.monus_succ_of_lt hv
  have hu : le (succ v) Q :: Γ ⊢[PRAAx] lt (monus Q (succ v)) Q :=
    Common.monus_succ_lt Q v hv
  have weights := next_weights S b Q e M (monus Q (succ v)) (cellChain S b Q e c v)
    (weights_congr S b e M (.eqRefl _) index prev.andE₂) inter.wk colours.wk hu
  exact .andI (lt_congr (cell_chain_succ S b Q e c v).eqSymm (.eqRefl _) (child_address_bounded S _ _ _))
    (weights_congr S b e M (cell_chain_succ S b Q e c v).eqSymm (.eqRefl _) weights)

private theorem chain_all (S b Q e c M v : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (weights : Γ ⊢[PRAAx] weightsMatch S c b Q e M)
    (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e)
    (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M) : Γ ⊢[PRAAx] chainLaw S b Q e c M v := by
  let P : Fm PTm (n + 1) := chainLaw (Syn.shift S) (Syn.shift b) (Syn.shift Q) (Syn.shift e) (Syn.shift c)
    (Syn.shift M) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_chainLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      chain_zero S b Q e c M hc weights
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_chainLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [inter, colours] using [subst_interlaced, subst_coloursBelow, subst_rowColours, subst_horizon]
    exact chain_succ _ _ _ _ _ _ (var 0) inter colours ih
  have all : Γ ⊢[PRAAx] .all P := induction_of_formula _ (chain_formula _ _ _ _ _ _ _) h0 (step1_of_all step)
  simpa only [P, subst_chainLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE v

section Chain

variable (S b Q e c M u : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (weights : Γ ⊢[PRAAx] weightsMatch S c b Q e M) (inter : Γ ⊢[PRAAx] interlaced b (rowColours S) Q (horizon S) e)
  (colours : Γ ⊢[PRAAx] coloursBelow (rowColours S) Q M)

include hc weights inter colours

/-- At every row count `u ≤ Q` the cell of the chain is in the table and its weights are the multiplicities of the rows
below `u` of the monomial. -/
theorem chain_weights (hu : Γ ⊢[PRAAx] le u Q) :
    Γ ⊢[PRAAx] lt (chainCell S b Q e c u) (tableSize S) ⋏ weightsMatch S (chainCell S b Q e c u) b u e M := by
  have law := Prf.impE (chain_all S b Q e c M (monus Q u) hc weights inter colours) (Common.monus_le_self Q u)
  exact .andI law.andE₁ (weights_congr S b e M (.eqRefl _) (Common.monus_monus_of_le hu) law.andE₂)

/-- For `u < Q` the word of the row `u` is an interlacing word of the profile of the cell at `u + 1`, below the word
bound, with the digits of the row. -/
theorem chain_word (hu : Γ ⊢[PRAAx] lt u Q) :
    Γ ⊢[PRAAx] rowSmall b (horizon S) u e (columns S) ⋏
      (interlacingFormula (profile S u (chainCell S b Q e c (succ u))) (rowWord S b u e) ⋏
        lt (rowWord S b u e) (wordBound (profile S u (chainCell S b Q e c (succ u))))) := by
  have above := (chain_weights S b Q e c M (succ u) hc weights inter colours hu).andE₂
  have small := row_small S b Q e M u _ above inter colours hu
  exact .andI small (.andI (row_word_interlacing S b Q e M u _ above inter colours hu) (row_word_bound S b u e u _ small))

/-- If the colours of the columns are below `M`, the chain ends in the cell zero. -/
theorem chain_bottom (columnBound : Γ ⊢[PRAAx] coloursBelow (columnColours S) (columns S) M) :
    Γ ⊢[PRAAx] chainCell S b Q e c zero ≐ zero := by
  have bottom := chain_weights S b Q e c M zero hc weights inter colours (zero_le Q)
  have match0 := bottom.andE₂
  refine zero_cell S _ bottom.andE₁ ?_
  unfold weightless
  ipra_enter [hj] with [match0, columnBound] using [subst_weightsMatch, subst_coloursBelow, subst_columns,
    subst_columnColours, subst_chainCell, ConciseIPRA.PTm.subst_zero]
  exact (weights_match_at _ _ _ _ _ _ _ zero match0 (colours_below_at _ _ _ (var 0) columnBound hj)
    (Order.lt_succ_of_le (zero_le _))).eqTrans (sum_zero _ _)

end Chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueChain
