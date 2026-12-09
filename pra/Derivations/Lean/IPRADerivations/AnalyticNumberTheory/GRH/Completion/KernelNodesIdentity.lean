import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesTerm

/-!
# The recentred coefficients as a sum over the quadrature nodes

Notation as in `WideCapTruncation` and `ChartRecentringCoefficients`: the positive quadrature at the
datum `y` has the nodes `i < M` with weights `w_i = weight(i,y)` and arguments
`a_i = argument(i,y)`; its Taylor coefficients are `c_e = ∑_{i<M} w_i a_i^e / e!`
(`column (matrix weight argument) e M y`), and the recentred coefficients are

  `r_j = ∑_{l < d+1-j} c_(j+l) C(j+l,j) 4^l / 8^(j+l)`         (`WideCapTruncation.recentred`).

Write `E_K(u) = ∑_{l<K} u^l / l!` (`truncatedExp u K`) and `K_j = (d+1) ∸ j`.

Proved here, as an object derivation for free terms (no hypothesis):

* `recentred_nodes`: `r_j = (1/8^j) · ∑_{i<M} w_i E_(K_j)(a_i/2) a_i^j / j!`
  (`nodeSum weight argument M d y j`), i.e. `8^j r_j = ∑_i w_i (a_i^j/j!) E_(d-j)(a_i/2)` for `j ≤ d`
  (and `r_j = 0` for `j > d`, where `K_j = 0`).

The proof writes `r_j` as the double sum `∑_{l<K_j} ∑_{i<M}` of the cells
`w_i (a_i^(j+l)/(j+l)!) C(j+l,j) 4^l/8^(j+l)` (`cellMatrix`), interchanges the two finite sums
(`GaussianRationalFubini.fubini`), and evaluates each inner sum over `l` by
`KernelNodesTerm.term_identity`.

Not proved here: nothing is assumed; the module has no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested swap_last)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at termsEqual sum_multiply)
open GaussianRationalFubini (row column rowBody columnBody rowSumBody columnSumBody row_entry column_entry
  row_sum_at column_sum_at rowFirst columnFirst subst_column subst_row)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at subst_inverseFactorial)
open GaussianScalarExponentialDiagonal (coefficient)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry)
open WideCapTruncation (chartNumerator subst_chartNumerator recentred recentredBody recentredData recentredTerm
  recentred_body_at subst_recentred subst_recentredData)
open KernelNodesTerm (halfPoint subst_halfPoint term_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Definitions -/

/-- The truncated exponential `E_K(u) = ∑_{l<K} u^l / l!`. -/
def truncatedExp (u K : PTm n) : PTm n := sum scalarBody K u
ipra_subst truncatedExp [subst_sum]

/-- The node term `w_i E_K(a_i/2) · a_i^j / j!`. -/
def nodeValue (weight argument : PTm 2) (i j K y : PTm n) : PTm n :=
  qmul (qmul (inst2 weight i y) (truncatedExp (halfPoint (inst2 argument i y)) K)) (coefficient (inst2 argument i y) j)
ipra_subst nodeValue [subst_qmul,subst_truncatedExp,subst_halfPoint,coefficient,subst_inverseFactorial,subst_power]

def nodeData (j K y : PTm n) : PTm n := pairT j (pairT K y)
ipra_subst nodeData

def nodeBody (weight argument : PTm 2) : PTm 2 :=
  nodeValue weight argument (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- `∑_{i<M} w_i E_(K_j)(a_i/2) a_i^j / j!` with `K_j = (d+1) ∸ j`. -/
def nodeSum (weight argument : PTm 2) (M d y j : PTm n) : PTm n :=
  sum (nodeBody weight argument) M (nodeData j (monus (succ d) j) y)
ipra_subst nodeSum [subst_sum,subst_nodeData]

/-- The cell `w_i (a_i^(j+l)/(j+l)!) · C(j+l,j) 4^l / 8^(j+l)`. -/
def cellValue (weight argument : PTm 2) (l i j y : PTm n) : PTm n :=
  qmul (qmul (inst2 weight i y) (coefficient (inst2 argument i y) (j+l)))
    (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l)))
ipra_subst cellValue [subst_qmul,coefficient,subst_inverseFactorial,subst_power,subst_radiusPoint,
  subst_chartNumerator]

/-- Rows `l` (offsets), columns `i` (nodes), data `(j,y)`. -/
def cellMatrix (weight argument : PTm 2) : PTm 3 :=
  cellValue weight argument (var 0) (var 1) (fstT (var 2)) (sndT (var 2))

/-! ### Reading the bodies -/

theorem node_body_at (weight argument : PTm 2) (i j K y : PTm n) :
    Γ ⊢[PRAAx] inst2 (nodeBody weight argument) i (nodeData j K y) ≐ nodeValue weight argument i j K y := by
  have t := snd_pair (Γ := Γ) j (pairT K y)
  simp only [inst2,nodeBody,nodeData,subst_nodeValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (nodeValue weight argument (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl i, fst_pair j (pairT K y), (congrFst t).eqTrans (fst_pair K y), (congrSnd t).eqTrans (snd_pair K y)]

theorem cell_at (weight argument : PTm 2) (l i j y : PTm n) :
    Γ ⊢[PRAAx] inst3 (cellMatrix weight argument) l i (pairT j y) ≐ cellValue weight argument l i j y := by
  simp only [cellMatrix,inst3,subst_cellValue,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (cellValue weight argument (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl l, .eqRefl i, fst_pair j y, snd_pair j y]

theorem matrix_at (weight argument : PTm 2) (i k y : PTm n) :
    inst3 (matrix weight argument) i k y = qmul (inst2 weight i y) (coefficient (inst2 argument i y) k) := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  try rfl

/-! ### Rows: the summands of `r_j` -/

theorem row_cell_entry (weight argument : PTm 2) (y j l i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (columnBody (matrix weight argument))) i
        (pairT (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) (pairT (j+l) y)) ≐
      inst3 (cellMatrix weight argument) (fstT (pairT l (pairT j y))) i (sndT (pairT l (pairT j y))) := by
  have left : Γ ⊢[PRAAx] inst2 (multiplyBody (columnBody (matrix weight argument))) i (pairT (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) (pairT (j+l) y)) ≐
      qmul (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) (j+l))) := by
    have e := column_entry (Γ := Γ) (matrix weight argument) i (j+l) y
    rw [matrix_at] at e
    exact (multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l)))) e)
  have right : Γ ⊢[PRAAx] inst3 (cellMatrix weight argument) (fstT (pairT l (pairT j y))) i (sndT (pairT l (pairT j y))) ≐
      cellValue weight argument l i j y :=
    (congrInst3 _ (fst_pair _ _) (.eqRefl i) (snd_pair _ _)).eqTrans (cell_at weight argument l i j y)
  exact left.eqTrans ((qmul_commutative _ _).eqTrans right.eqSymm)

/-- The `l`-th summand of `r_j` is the `l`-th row of the cell matrix. -/
theorem recentred_row (weight argument : PTm 2) (M y j l : PTm n) :
    Γ ⊢[PRAAx] recentredTerm weight argument M y j l ≐ row (cellMatrix weight argument) l M (pairT j y) := by
  have entries : Γ ⊢[PRAAx] termsEqual (multiplyBody (columnBody (matrix weight argument)))
      (rowBody (cellMatrix weight argument)) M (pairT (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) (pairT (j+l) y)) (pairT l (pairT j y)) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT,subst_radiusPoint,subst_chartNumerator,Syn.subst_shift,Syn.shift_subst]
    exact row_cell_entry weight argument _ _ _ (var 0 : PTm (n+1))
  show Γ ⊢[PRAAx] qmul (column (matrix weight argument) (j+l) M y) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐ _
  exact (qmul_commutative _ _).eqTrans
    ((sum_multiply (columnBody (matrix weight argument)) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) M (pairT (j+l) y)).eqSymm.eqTrans
      (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries))

/-- `r_j = ∑_{l<K_j} ∑_{i<M} cell(l,i)`. -/
theorem recentred_rows (weight argument : PTm 2) (M d y j : PTm n) :
    Γ ⊢[PRAAx] recentred weight argument M d y j ≐
      rowFirst (cellMatrix weight argument) (monus (succ d) j) M (pairT j y) := by
  have entries : Γ ⊢[PRAAx] termsEqual (recentredBody weight argument) (rowSumBody (cellMatrix weight argument))
      (monus (succ d) j) (recentredData j M y) (pairT M (pairT j y)) := by
    unfold termsEqual
    ipra_enter [hl] using [subst_pairT,subst_recentredData,Syn.subst_shift,Syn.shift_subst]
    exact (recentred_body_at weight argument _ _ _ (var 0 : PTm (n+1))).eqTrans
      ((recentred_row weight argument _ _ _ (var 0 : PTm (n+1))).eqTrans
        (GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _).eqSymm (congrPairT (.eqRefl _) (snd_pair _ _).eqSymm)))
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries

/-! ### Columns: one node -/

/-- `w (R (m h)) = (R (w m)) h`. -/
theorem regroup (w R m h : PTm n) : Γ ⊢[PRAAx] qmul w (qmul R (qmul m h)) ≐ qmul (qmul R (qmul w m)) h :=
  (commute_nested w R (qmul m h)).eqTrans ((qmul_congr (.eqRefl R) (qmul_associative w m h).eqSymm).eqTrans
    (qmul_associative R (qmul w m) h).eqSymm)

/-- `(R (w m)) E = R ((w E) m)`. -/
theorem regroup_exp (R w m E : PTm n) : Γ ⊢[PRAAx] qmul (qmul R (qmul w m)) E ≐ qmul R (qmul (qmul w E) m) :=
  (qmul_associative R (qmul w m) E).eqTrans (qmul_congr (.eqRefl R) (swap_last w m E))

theorem cell_split (weight argument : PTm 2) (l i j y : PTm n) :
    Γ ⊢[PRAAx] cellValue weight argument l i j y ≐
      qmul (qmul (radiusPoint one (pw (num 8) j)) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) j)))
        (coefficient (halfPoint (inst2 argument i y)) l) :=
  (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (term_identity (inst2 argument i y) j l)).eqTrans
    (regroup _ _ _ _))

theorem column_cell_entry (weight argument : PTm 2) (i j y l : PTm n) :
    Γ ⊢[PRAAx] inst3 (cellMatrix weight argument) l (fstT (pairT i (pairT j y))) (sndT (pairT i (pairT j y))) ≐
      inst2 (multiplyBody scalarBody) l
        (pairT (qmul (radiusPoint one (pw (num 8) j)) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) j)))
          (halfPoint (inst2 argument i y))) := by
  have right := multiply_body_at (Γ := Γ) scalarBody
    (qmul (radiusPoint one (pw (num 8) j)) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) j)))
    l (halfPoint (inst2 argument i y))
  rw [scalar_body_at] at right
  exact (congrInst3 _ (.eqRefl l) (fst_pair _ _) (snd_pair _ _)).eqTrans ((cell_at weight argument l i j y).eqTrans
    ((cell_split weight argument l i j y).eqTrans right.eqSymm))

/-- The `i`-th column of the cell matrix is `(1/8^j) · w_i E_K(a_i/2) a_i^j/j!`. -/
theorem node_column (weight argument : PTm 2) (i K j y : PTm n) :
    Γ ⊢[PRAAx] column (cellMatrix weight argument) i K (pairT j y) ≐
      qmul (radiusPoint one (pw (num 8) j)) (nodeValue weight argument i j K y) := by
  have entries : Γ ⊢[PRAAx] termsEqual (columnBody (cellMatrix weight argument)) (multiplyBody scalarBody) K
      (pairT i (pairT j y)) (pairT (qmul (radiusPoint one (pw (num 8) j)) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) j))) (halfPoint (inst2 argument i y))) := by
    unfold termsEqual
    ipra_enter [hl] using [subst_pairT,subst_qmul,subst_radiusPoint,subst_halfPoint,
      GaussianScalarExponentialDiagonal.subst_coefficient,Syn.subst_shift,Syn.shift_subst]
    exact column_cell_entry weight argument _ _ _ (var 0 : PTm (n+1))
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries).eqTrans
    ((sum_multiply scalarBody (qmul (radiusPoint one (pw (num 8) j)) (qmul (inst2 weight i y) (coefficient (inst2 argument i y) j))) K (halfPoint (inst2 argument i y))).eqTrans (regroup_exp _ _ _ _))

/-! ### The identity -/

theorem node_entry (weight argument : PTm 2) (K j y i : PTm n) :
    Γ ⊢[PRAAx] column (cellMatrix weight argument) i (fstT (pairT K (pairT j y))) (sndT (pairT K (pairT j y))) ≐
      inst2 (multiplyBody (nodeBody weight argument)) i (pairT (radiusPoint one (pw (num 8) j)) (nodeData j K y)) :=
  (GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl i) (snd_pair _ _))).eqTrans ((node_column weight argument i K j y).eqTrans
    ((qmul_congr (.eqRefl _) (node_body_at weight argument i j K y).eqSymm).eqTrans
      (multiply_body_at _ _ _ _).eqSymm))

/-- `r_j = (1/8^j) ∑_{i<M} w_i E_(K_j)(a_i/2) a_i^j/j!`, `K_j = (d+1) ∸ j`. -/
theorem recentred_nodes (weight argument : PTm 2) (M d y j : PTm n) :
    Γ ⊢[PRAAx] recentred weight argument M d y j ≐
      qmul (radiusPoint one (pw (num 8) j)) (nodeSum weight argument M d y j) := by
  have entries : Γ ⊢[PRAAx] termsEqual (columnSumBody (cellMatrix weight argument))
      (multiplyBody (nodeBody weight argument)) M (pairT (monus (succ d) j) (pairT j y))
      (pairT (radiusPoint one (pw (num 8) j)) (nodeData j (monus (succ d) j) y)) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT,subst_radiusPoint,subst_nodeData,Syn.subst_shift,Syn.shift_subst]
    exact node_entry weight argument _ _ _ (var 0 : PTm (n+1))
  exact (recentred_rows weight argument M d y j).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries).eqTrans
      (sum_multiply (nodeBody weight argument) _ M (nodeData j (monus (succ d) j) y))))

#print axioms recentred_nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesIdentity
