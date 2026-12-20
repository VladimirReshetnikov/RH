import IPRADerivations.Analysis.Polynomials.Translation.ChartRecentringBinomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapTruncation
import IPRADerivations.Core.EvalTactics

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
open GaussianRationalHorner (qmul evaluate subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row column columnBody rowFirst subst_column)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at)
open GaussianFiniteLaplaceMoments (matrix)
open WideCapTruncation (recentred recentred_body_at tailValue tail_body_at tailTerm)
open ChartRecentringBinomial (chartPoint chartWeight chartMatrix chart_matrix_at chart_power chart_weight_above
  subst_chartWeight)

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
  ipra_eval [expansionMatrix, expansionData, subst_qmul, subst_column, subst_chartWeight, subst_power]

theorem weight_at (weight argument : PTm 2) (e i M y : PTm n) :
    Γ ⊢[PRAAx] inst3 (weightMatrix weight argument) e i (pairT M y) ≐
      qmul (column (matrix weight argument) e M y) (chartWeight e i) := by
  ipra_eval [weightMatrix, subst_qmul, subst_column, subst_chartWeight]

/-! ### Rows: the binomial expansion of each power -/

/-- `c_e · ∑_{i < L} P(e,i) v^i` is the `e`-th row of the expansion matrix. -/
theorem row_scaled (weight argument : PTm 2) (e L M y v : PTm n) :
    Γ ⊢[PRAAx] qmul (column (matrix weight argument) e M y) (row chartMatrix e L v) ≐
      row (expansionMatrix weight argument) e L (expansionData M y v) := by
  ipra_qsum_congr [hi]
  rw [chart_matrix_at]
  exact (expansion_at weight argument _ (var 0) _ _ _).eqSymm

/-- `F_M(z) = ∑_{e ≤ d} ∑_{i ≤ d} c_e P(e,i) v^i`, summed row by row. -/
theorem evaluate_rows (weight argument : PTm 2) (M d y v : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐
      rowFirst (expansionMatrix weight argument) (succ d) (succ d) (expansionData M y v) := by
  ipra_rw [GaussianBivariatePowerExpansion.evaluate_power_sum _ d _ (buffer_length weight argument d M y)]
  ipra_qsum_congr [he] using [GaussianBivariatePowerExpansion.powerSum, rowFirst]
  exact (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans
    ((qmul_congr (coefficient_at weight argument _ _ _ (var 0) he) (chart_power (var 0) _ _ he)).eqTrans
      (row_scaled weight argument (var 0) _ _ _ _))

/-! ### Columns: the recentred coefficients -/

/-- The `i`-th column of the expansion matrix is `v^i ∑_e c_e P(e,i)`. -/
theorem column_factor (weight argument : PTm 2) (i N M y v : PTm n) :
    Γ ⊢[PRAAx] column (expansionMatrix weight argument) i N (expansionData M y v) ≐
      qmul (power v i) (column (weightMatrix weight argument) i N (pairT M y)) := by
  ipra_qsum_congr [he]
  ipra_rw [expansion_at, weight_at]
  ipra_gauss_eq

/-- `∑_{e ≤ d} c_e P(e,i) = r_i` for `i ≤ d`. -/
theorem recentred_column (weight argument : PTm 2) (i M d y : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] column (weightMatrix weight argument) i (succ d) (pairT M y) ≐ recentred weight argument M d y i := by
  have head : Γ ⊢[PRAAx] column (weightMatrix weight argument) i (succ d) (pairT M y) ≐
      sum (offB (columnBody (weightMatrix weight argument))) (monus (succ d) i) (pairT i (pairT i (pairT M y))) := by
    ipra_qsum_cut from (eq_add_of_le (le_trans (Common.le_of_lt_succ hi) (le_succ_self d))) [he]
    exact (weight_at weight argument (var 0) _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (chart_weight_above (var 0) _ he)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_right _))
  refine head.eqTrans ?_
  ipra_qsum_congr [hl] using [recentred]
  exact (weight_at weight argument _ _ _ _).eqTrans (recentred_body_at weight argument _ _ _ (var 0)).eqSymm

theorem tail_term_congr (weight argument : PTm 2) (M d y v : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] tailTerm weight argument M d y v i ≐ tailTerm weight argument M d y v j := by
  ipra_congr (tailTerm weight argument (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) with
    [h, .eqRefl M, .eqRefl d, .eqRefl y, .eqRefl v]

/-! ### The expansion -/

/-- `F_M((4+v)/8) = ∑_{i ≤ d} r_i v^i`. -/
theorem chart_expansion (weight argument : PTm 2) (M d y v : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐ tailValue weight argument M d zero y v := by
  ipra_rw [evaluate_rows]
  ipra_qsum_fubini
  ipra_qsum_congr [hi] with [_hz := (monus_zero (Γ := Γ) (succ d)).eqSymm] using [tailValue]
  exact (column_factor weight argument (var 0) _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (recentred_column weight argument (var 0) _ _ _ hi)).eqTrans
      ((qmul_commutative _ _).eqTrans ((tail_term_congr weight argument _ _ _ _ (zero_add (var 0)).eqSymm).eqTrans
        (tail_body_at weight argument zero _ _ _ _ (var 0)).eqSymm)))

#print axioms chart_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringExpansion
