import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringBinomial

/-!
# The exact expansion of the short window in the chart coordinate of the next centre

Notation as in `WideCapTruncation` and `ChartRecentringBinomial`: `c_e = c_e(M)` is the `e`-th
Taylor coefficient of the positive quadrature over its first `M` nodes at the datum `y`,
`F_M(z) = ∑_{e ≤ d} c_e z^e` its Taylor polynomial of degree `d` (`evaluate (buffer …)`),
`z = (4+v)/8` (`chartPoint v`), `P(e,i) = C(e,i) 4^(e-i)/8^e` and

  `r_i = ∑_{i ≤ e ≤ d} c_e P(e,i)`                                (`WideCapTruncation.recentred`).

Proved here, as an object derivation for free terms (no hypothesis):

* `chart_expansion`: `F_M((4+v)/8) = ∑_{i ≤ d} r_i v^i`, i.e. `F_M(chartPoint v)` is the full
  recentred polynomial `tailValue … zero …` (the tail `T_h` of `WideCapTruncation` from `h = 0`).

The proof expands `z^e = ∑_{i ≤ d} P(e,i) v^i` (`ChartRecentringBinomial.chart_power`, valid for
every `e ≤ d` with the summands above the diagonal zero), interchanges the two finite sums over the
square `e, i ≤ d` (`GaussianRationalFubini.fubini`), and reads the inner sum
`∑_{e ≤ d} c_e P(e,i)` as `r_i`: its summands with `e < i` vanish and the others are the summands
of `recentred` shifted by `i` (`recentred_column`).

Not proved here: nothing is assumed; the module has no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringExpansion

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate subst_qmul subst_qadd subst_evaluate)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add)
open GaussianRationalReciprocal (power power_canonical subst_power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum sum_canonical sum_multiply multiplyBody termsEqual subst_termsEqual subst_sum)
open GaussianRationalFubini (row column rowBody columnBody rowSumBody columnSumBody row_entry column_entry
  rowFirst columnFirst subst_column subst_row zero_body_sum)
open GaussianRationalFiniteProduct (offset_at)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at subst_buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open WideCapTruncation (recentred recentredBody recentredData recentred_body_at tailValue tailBody tailData
  tail_body_at tailTerm subst_recentredData subst_tailData subst_tailValue subst_recentred)
open ChartRecentringBinomial (chartPoint chartWeight chartMatrix chart_matrix_at chart_power chart_weight_above
  subst_chartWeight subst_chartPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The two matrices -/

/-- `(e,i,(M,(y,v))) ↦ c_e(M,y) · P(e,i) v^i`. -/
def expansionMatrix (weight argument : PTm 2) : PTm 3 :=
  qmul (column (matrix weight argument) (var 0) (fstT (var 2)) (fstT (sndT (var 2))))
    (qmul (chartWeight (var 0) (var 1)) (power (sndT (sndT (var 2))) (var 1)))

/-- `(e,i,(M,y)) ↦ c_e(M,y) · P(e,i)`. -/
def weightMatrix (weight argument : PTm 2) : PTm 3 :=
  qmul (column (matrix weight argument) (var 0) (fstT (var 2)) (sndT (var 2))) (chartWeight (var 0) (var 1))

def expansionData (M y v : PTm n) : PTm n := pairT M (pairT y v)
ipra_subst expansionData

theorem expansion_at (weight argument : PTm 2) (e i M y v : PTm n) :
    Γ ⊢[PRAAx] inst3 (expansionMatrix weight argument) e i (expansionData M y v) ≐
      qmul (column (matrix weight argument) e M y) (qmul (chartWeight e i) (power v i)) := by
  have t := snd_pair (Γ := Γ) M (pairT y v)
  simp only [expansionMatrix,expansionData,inst3,subst_qmul,subst_column,subst_chartWeight,subst_power,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]
  ipra_congr (qmul (column (matrix weight argument) (var 0) (var 1) (var 2))
    (qmul (chartWeight (var 0) (var 3)) (power (var 4) (var 3))) : PTm 5) with
    [.eqRefl e, fst_pair M (pairT y v), t.fstE, .eqRefl i, t.sndE]

theorem weight_at (weight argument : PTm 2) (e i M y : PTm n) :
    Γ ⊢[PRAAx] inst3 (weightMatrix weight argument) e i (pairT M y) ≐
      qmul (column (matrix weight argument) e M y) (chartWeight e i) := by
  simp only [weightMatrix,inst3,subst_qmul,subst_column,subst_chartWeight,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]
  ipra_congr (qmul (column (matrix weight argument) (var 0) (var 1) (var 2)) (chartWeight (var 0) (var 3)) :
    PTm 4) with [.eqRefl e, fst_pair M y, snd_pair M y, .eqRefl i]

/-! ### Rows: the binomial expansion of each power -/

theorem row_scaled_entry (weight argument : PTm 2) (e M y v i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (rowBody chartMatrix)) i (pairT (column (matrix weight argument) e M y) (pairT e v)) ≐
      inst3 (expansionMatrix weight argument) (fstT (pairT e (expansionData M y v))) i
        (sndT (pairT e (expansionData M y v))) := by
  have left := row_entry (Γ := Γ) chartMatrix e i v
  have read : Γ ⊢[PRAAx] inst3 chartMatrix e i v ≐ qmul (chartWeight e i) (power v i) := by
    rw [chart_matrix_at]; exact .eqRefl _
  have right : Γ ⊢[PRAAx] inst3 (expansionMatrix weight argument) (fstT (pairT e (expansionData M y v))) i
      (sndT (pairT e (expansionData M y v))) ≐ inst3 (expansionMatrix weight argument) e i (expansionData M y v) :=
    congrInst3 _ (fst_pair _ _) (.eqRefl i) (snd_pair _ _)
  exact (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (left.eqTrans read)).eqTrans
      ((expansion_at weight argument e i M y v).eqSymm.eqTrans right.eqSymm))

/-- `c_e · ∑_{i < L} P(e,i) v^i` is the `e`-th row of the expansion matrix. -/
theorem row_scaled (weight argument : PTm 2) (e L M y v : PTm n) :
    Γ ⊢[PRAAx] qmul (column (matrix weight argument) e M y) (row chartMatrix e L v) ≐
      row (expansionMatrix weight argument) e L (expansionData M y v) := by
  have entries : Γ ⊢[PRAAx] termsEqual (multiplyBody (rowBody chartMatrix)) (rowBody (expansionMatrix weight argument)) L
      (pairT (column (matrix weight argument) e M y) (pairT e v)) (pairT e (expansionData M y v)) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT,subst_column,subst_expansionData,Syn.subst_shift,Syn.shift_subst]
    exact row_scaled_entry weight argument _ _ _ _ (var 0)
  exact (sum_multiply (rowBody chartMatrix) _ L (pairT e v)).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries)

theorem evaluate_entry (weight argument : PTm 2) (M d y v e : PTm n) (he : Γ ⊢[PRAAx] lt e (succ d)) :
    Γ ⊢[PRAAx] inst2 GaussianRationalPowerExpansion.termBody e
        (GaussianRationalPowerExpansion.data (buffer weight argument d M y) d (chartPoint v)) ≐
      row (expansionMatrix weight argument) e (fstT (pairT (succ d) (expansionData M y v)))
        (sndT (pairT (succ d) (expansionData M y v))) := by
  let C := buffer weight argument d M y
  have term : Γ ⊢[PRAAx] GaussianOffDominantTerms.term C d (chartPoint v) e ≐
      qmul (column (matrix weight argument) e M y) (row chartMatrix e (succ d) v) := by
    unfold GaussianOffDominantTerms.term
    exact qmul_congr (coefficient_at weight argument d M y e he) (chart_power e (succ d) v he)
  have index : Γ ⊢[PRAAx] row (expansionMatrix weight argument) e (succ d) (expansionData M y v) ≐
      row (expansionMatrix weight argument) e (fstT (pairT (succ d) (expansionData M y v)))
        (sndT (pairT (succ d) (expansionData M y v))) :=
    GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _).eqSymm (congrPairT (.eqRefl e) (snd_pair _ _).eqSymm)
  exact (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans
    (term.eqTrans ((row_scaled weight argument e (succ d) M y v).eqTrans index))

/-- `F_M(z) = ∑_{e ≤ d} ∑_{i ≤ d} c_e P(e,i) v^i`, summed row by row. -/
theorem evaluate_rows (weight argument : PTm 2) (M d y v : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐
      rowFirst (expansionMatrix weight argument) (succ d) (succ d) (expansionData M y v) := by
  have entries : Γ ⊢[PRAAx] termsEqual GaussianRationalPowerExpansion.termBody (rowSumBody (expansionMatrix weight argument))
      (succ d) (GaussianRationalPowerExpansion.data (buffer weight argument d M y) d (chartPoint v))
      (pairT (succ d) (expansionData M y v)) := by
    unfold termsEqual
    ipra_enter [he] using [subst_pairT,subst_expansionData,GaussianRationalPowerExpansion.subst_data,subst_buffer,
      subst_chartPoint,Syn.subst_shift,Syn.shift_subst]
    exact evaluate_entry weight argument _ _ _ _ (var 0) he
  exact (GaussianBivariatePowerExpansion.evaluate_power_sum _ d _ (buffer_length weight argument d M y)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries)

/-! ### Columns: the recentred coefficients -/

theorem column_factor_entry (weight argument : PTm 2) (i M y v e : PTm n) :
    Γ ⊢[PRAAx] inst3 (expansionMatrix weight argument) e (fstT (pairT i (expansionData M y v)))
        (sndT (pairT i (expansionData M y v))) ≐
      inst2 (multiplyBody (columnBody (weightMatrix weight argument))) e (pairT (power v i) (pairT i (pairT M y))) := by
  let c := column (matrix weight argument) e M y
  let P := chartWeight e i
  let V := power v i
  have left : Γ ⊢[PRAAx] inst3 (expansionMatrix weight argument) e (fstT (pairT i (expansionData M y v)))
      (sndT (pairT i (expansionData M y v))) ≐ inst3 (expansionMatrix weight argument) e i (expansionData M y v) :=
    congrInst3 _ (.eqRefl e) (fst_pair _ _) (snd_pair _ _)
  have algebra : Γ ⊢[PRAAx] qmul c (qmul P V) ≐ qmul V (qmul c P) :=
    (qmul_associative c P V).eqSymm.eqTrans (qmul_commutative _ _)
  have right : Γ ⊢[PRAAx] inst2 (multiplyBody (columnBody (weightMatrix weight argument))) e
      (pairT V (pairT i (pairT M y))) ≐ qmul V (qmul c P) :=
    (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqTrans
      (qmul_congr (.eqRefl V) ((column_entry _ e i (pairT M y)).eqTrans (weight_at weight argument e i M y)))
  exact left.eqTrans ((expansion_at weight argument e i M y v).eqTrans (algebra.eqTrans right.eqSymm))

/-- The `i`-th column of the expansion matrix is `v^i ∑_e c_e P(e,i)`. -/
theorem column_factor (weight argument : PTm 2) (i N M y v : PTm n) :
    Γ ⊢[PRAAx] column (expansionMatrix weight argument) i N (expansionData M y v) ≐
      qmul (power v i) (column (weightMatrix weight argument) i N (pairT M y)) := by
  have entries : Γ ⊢[PRAAx] termsEqual (columnBody (expansionMatrix weight argument))
      (multiplyBody (columnBody (weightMatrix weight argument))) N (pairT i (expansionData M y v))
      (pairT (power v i) (pairT i (pairT M y))) := by
    unfold termsEqual
    ipra_enter [he] using [subst_pairT,subst_expansionData,subst_power,Syn.subst_shift,Syn.shift_subst]
    exact column_factor_entry weight argument _ _ _ _ (var 0)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries).eqTrans
    (sum_multiply (columnBody (weightMatrix weight argument)) (power v i) N (pairT i (pairT M y)))

theorem below_entry (weight argument : PTm 2) (i M y e : PTm n) (he : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] inst3 (weightMatrix weight argument) e (fstT (pairT i (pairT M y))) (sndT (pairT i (pairT M y))) ≐
      inst2 (qzero : PTm 2) e (pairT M y) := by
  have z : inst2 (qzero : PTm 2) e (pairT M y) = qzero := by simp [inst2,GaussianRationalHorner.subst_qzero]
  rw [z]
  exact (congrInst3 _ (.eqRefl e) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((weight_at weight argument e i M y).eqTrans ((qmul_congr (.eqRefl _) (chart_weight_above e i he)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_right _)))

theorem offset_entry (weight argument : PTm 2) (i M y l : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (columnBody (weightMatrix weight argument))) l (pairT i (pairT i (pairT M y))) ≐
      inst2 (recentredBody weight argument) l (recentredData i M y) :=
  (offset_at _ _ _ _).eqTrans ((column_entry _ (i+l) i (pairT M y)).eqTrans
    ((weight_at weight argument (i+l) i M y).eqTrans (recentred_body_at weight argument i M y l).eqSymm))

/-- `∑_{e ≤ d} c_e P(e,i) = r_i` for `i ≤ d`. -/
theorem recentred_column (weight argument : PTm 2) (i M d y : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] column (weightMatrix weight argument) i (succ d) (pairT M y) ≐ recentred weight argument M d y i := by
  let K := monus (succ d) i
  let G := weightMatrix weight argument
  have hle : Γ ⊢[PRAAx] le i (succ d) := le_trans (Common.le_of_lt_succ hi) (le_succ_self d)
  have zeros : Γ ⊢[PRAAx] termsEqual (columnBody G) (qzero : PTm 2) i (pairT i (pairT M y)) (pairT M y) := by
    unfold termsEqual
    ipra_enter [he] using [subst_pairT,Syn.subst_shift,Syn.shift_subst]
    exact below_entry weight argument _ _ _ (var 0) he
  have shifted : Γ ⊢[PRAAx] termsEqual (offB (columnBody G)) (recentredBody weight argument) K
      (pairT i (pairT i (pairT M y))) (recentredData i M y) := by
    unfold termsEqual
    ipra_enter [hl] using [subst_pairT,subst_recentredData,Syn.subst_shift,Syn.shift_subst]
    exact offset_entry weight argument _ _ _ (var 0)
  have low : Γ ⊢[PRAAx] sum (columnBody G) i (pairT i (pairT M y)) ≐ qzero :=
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ zeros).eqTrans (zero_body_sum i (pairT M y))
  have high : Γ ⊢[PRAAx] sum (offB (columnBody G)) K (pairT i (pairT i (pairT M y))) ≐
      recentred weight argument M d y i := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ shifted
  exact (GaussianRationalFiniteSum.sum_index_congr _ (eq_add_of_le hle) (.eqRefl _)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ i K _).eqTrans ((qadd_congr low high).eqTrans
      (qzero_add _ (sum_canonical _ _ _))))

theorem tail_term_congr (weight argument : PTm 2) (M d y v : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] tailTerm weight argument M d y v i ≐ tailTerm weight argument M d y v j := by
  ipra_congr (tailTerm weight argument (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) with
    [h, .eqRefl M, .eqRefl d, .eqRefl y, .eqRefl v]

theorem column_entry_tail (weight argument : PTm 2) (M d y v i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] column (expansionMatrix weight argument) i (fstT (pairT (succ d) (expansionData M y v)))
        (sndT (pairT (succ d) (expansionData M y v))) ≐
      inst2 (tailBody weight argument) i (tailData zero v d M y) := by
  have index : Γ ⊢[PRAAx] column (expansionMatrix weight argument) i (fstT (pairT (succ d) (expansionData M y v)))
        (sndT (pairT (succ d) (expansionData M y v))) ≐
      column (expansionMatrix weight argument) i (succ d) (expansionData M y v) :=
    GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl i) (snd_pair _ _))
  have term : Γ ⊢[PRAAx] qmul (power v i) (recentred weight argument M d y i) ≐ tailTerm weight argument M d y v i :=
    qmul_commutative _ _
  exact index.eqTrans ((column_factor weight argument i (succ d) M y v).eqTrans
    ((qmul_congr (.eqRefl _) (recentred_column weight argument i M d y hi)).eqTrans
      (term.eqTrans ((tail_term_congr weight argument M d y v (zero_add i).eqSymm).eqTrans
        (tail_body_at weight argument zero v d M y i).eqSymm))))

/-! ### The expansion -/

/-- `F_M((4+v)/8) = ∑_{i ≤ d} r_i v^i`. -/
theorem chart_expansion (weight argument : PTm 2) (M d y v : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐ tailValue weight argument M d zero y v := by
  have entries : Γ ⊢[PRAAx] termsEqual (columnSumBody (expansionMatrix weight argument)) (tailBody weight argument)
      (succ d) (pairT (succ d) (expansionData M y v)) (tailData zero v d M y) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT,subst_expansionData,subst_tailData,Syn.subst_shift,Syn.shift_subst]
    exact column_entry_tail weight argument _ _ _ _ (var 0) hi
  exact (evaluate_rows weight argument M d y v).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries).eqTrans
      (GaussianRationalFiniteSum.sum_index_congr _ (monus_zero _).eqSymm (.eqRefl _))))

#print axioms chart_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringExpansion
