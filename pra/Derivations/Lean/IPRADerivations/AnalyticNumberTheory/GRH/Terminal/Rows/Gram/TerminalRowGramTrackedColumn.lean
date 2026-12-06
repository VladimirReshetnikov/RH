import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardSchedule
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! # Follow an original column through Gram elimination

The fraction-free pivot program scales each surviving column's norm
bound by the same product of squared pivots. Track an arbitrary living
column by its original index so its individual cap can be used after
any number of pivots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramTrackedColumn

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative subst_diagonalValue)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (residual_diagonal_order)
open TerminalRowGramHadamardSchedule (stageTable stageCap subst_stageTable subst_stageCap
  stage_table_zero stage_cap_zero stage_table_succ stage_cap_succ stage_width_succ)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive eq_le subst_rationalLE)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianPositiveRealArithmetic (sign sign_multiply)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (w : PTm 2) (A b N x j : PTm n) : PTm n := stageTable w A b N x scalarOne j

def factor (w : PTm 2) (A b N x j : PTm n) : PTm n := stageCap w A b N x scalarOne j

ipra_subst table [subst_stageTable, subst_scalarOne]
ipra_subst factor [subst_stageCap, subst_scalarOne]

theorem table_zero (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] table w A b N x zero ≐ A :=
  stage_table_zero w A b N x scalarOne

theorem factor_zero (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] factor w A b N x zero ≐ scalarOne :=
  stage_cap_zero w A b N x scalarOne

theorem table_succ (w : PTm 2) (A b N x j : PTm n) :
    Γ ⊢[PRAAx] table w A b N x (succ j) ≐
      residualColumns w (table w A b N x j) b (monus N (succ j)) x :=
  stage_table_succ w A b N x scalarOne j

theorem factor_succ (w : PTm 2) (A b N x j : PTm n) :
    let d := diagonalValue w (table w A b N x j) b x zero
    Γ ⊢[PRAAx] factor w A b N x (succ j) ≐ multiply (multiply d d) (factor w A b N x j) :=
  stage_cap_succ w A b N x scalarOne j

theorem pivot_sign (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] sign (diagonalValue w A b x i) :=
  nonnegative_of_lower (natCode zero) _ (natCode_nonnegative zero) (diagonal_value_nonnegative w A b x i)

theorem factor_sign (w : PTm 2) (A b N x j : PTm n) :
    Γ ⊢[PRAAx] sign (factor w A b N x j) := by
  have all : Γ ⊢[PRAAx] .all (sign (factor w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_factor, GaussianPositiveRealArithmetic.subst_sign]
    · have oneSign : Γ ⊢[PRAAx] sign (scalarOne : PTm n) :=
        GaussianRationalL1.nonnegative_of_representation _ one one (le_refl one)
          (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
      exact GaussianPositiveRealArithmetic.sign_congr (factor_zero w A b N x).eqSymm oneSign
    · let f := factor w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0)
      have positive := pivot_sign (Γ := sign f :: Γ.map Fm.shift) w
        (table w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0))
        (Syn.shift b) (Syn.shift x) zero
      exact GaussianPositiveRealArithmetic.sign_congr (factor_succ w _ _ _ _ (var 0)).eqSymm
        (sign_multiply _ _ (sign_multiply _ _ positive positive) Prf.hyp0)
  ipra_simpa_inst [subst_factor, GaussianPositiveRealArithmetic.subst_sign] using all.allE j

private def tracked (w : PTm 2) (A b N x i C j : PTm n) : Fm PTm n :=
  le j i ⟶ rationalLE (diagonalValue w (table w A b N x j) b x (monus i j))
    (multiply (factor w A b N x j) C)

ipra_subst tracked [subst_le, subst_rationalLE, subst_diagonalValue, subst_table, subst_factor, subst_multiply, PTm.subst_monus]

private theorem tracked_zero (w : PTm 2) (A b N x i C : PTm n)
    (bound : Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) C) :
    Γ ⊢[PRAAx] tracked w A b N x i C zero := by
  refine .impI ?_
  have d₀ : Γ ⊢[PRAAx] diagonalValue w (table w A b N x zero) b x (monus i zero) ≐
      diagonalValue w A b x i := by
    ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [table_zero w A b N x, .eqRefl b, .eqRefl x, monus_zero i] using [subst_diagonalValue]
  have id : Γ ⊢[PRAAx] RationalArgmin.rationalEq C (multiply scalarOne C) := by
    apply RationalGaussianEmbedding.rational_equal_of_embed
    exact (RationalGaussianEmbedding.embed_multiply scalarOne C).eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr RationalGaussianEmbedding.embed_one (.eqRefl _)).eqTrans
        (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (RationalGaussianEmbedding.embed_canonical _))) |>.eqSymm
  exact rationalLE_congr d₀.wk.eqSymm
    (multiply_congr (factor_zero w A b N x).wk.eqSymm (.eqRefl _))
    (transitive bound.wk (eq_le id.wk))

private theorem tracked_succ (w : PTm 2) (A b N x i C j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (previous : Γ ⊢[PRAAx] tracked w A b N x i C j) :
    Γ ⊢[PRAAx] tracked w A b N x i C (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) i :: Γ
  let T := table w A b N x j
  let S := factor w A b N x j
  let d := diagonalValue w T b x zero
  let k := monus N (succ j)
  let l := monus i (succ j)
  have head : Δ ⊢[PRAAx] le (succ j) i := Prf.hyp0
  have split := eq_add_of_le head
  have splitN := eq_add_of_le (le_trans head (le_of_lt hi.wk))
  have live : Δ ⊢[PRAAx] lt l k := by
    have cmp := lt_congr split splitN hi.wk
    change Δ ⊢[PRAAx] le (succ (succ j+l)) (succ j+k) at cmp
    change Δ ⊢[PRAAx] le (succ l) k
    ipra_le sl cmp
  have back := (previous.wk.impE (le_trans (le_succ_self j) head))
  have read := stage_width_succ i j head
  have old : Δ ⊢[PRAAx] rationalLE (diagonalValue w T b x (succ l)) (multiply S C) := by
    apply rationalLE_congr ?_ (.eqRefl _) back
    ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl T, .eqRefl b, .eqRefl x, read] using [subst_diagonalValue]
  have positive := pivot_sign (Γ := Δ) w T b x zero
  have next := transitive (residual_diagonal_order w T b k x l live)
    (multiply_monotone (multiply d d) _ _ (sign_multiply d d positive positive) old)
  refine rationalLE_congr ?_ ?_ next
  · ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(table_succ w A b N x j).eqSymm, .eqRefl b, .eqRefl x, .eqRefl l]
      using [subst_diagonalValue]
  · exact (multiply_associative (multiply d d) S C).eqSymm.eqTrans
      (multiply_congr (factor_succ w A b N x j).eqSymm (.eqRefl C))

/-- A cap on the original column at index `i` still applies, scaled by
the exact pivot factor, to its image at index `i−j` after `j` pivots. -/
theorem tracked_column_cap (w : PTm 2) (A b N x i C j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j i)
    (bound : Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) C) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (table w A b N x j) b x (monus i j))
      (multiply (factor w A b N x j) C) := by
  have hs := Order.shift_lt hi
  have all : Γ ⊢[PRAAx] .all (tracked w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift i) (Syn.shift C) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_tracked]
    · exact tracked_zero w A b N x i C bound
    · exact tracked_succ w _ _ _ _ _ _ (var 0) hs.wk Prf.hyp0
  have atJ : Γ ⊢[PRAAx] tracked w A b N x i C j := by
    ipra_simpa_inst [subst_tracked] using all.allE j
  exact atJ.impE hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramTrackedColumn
