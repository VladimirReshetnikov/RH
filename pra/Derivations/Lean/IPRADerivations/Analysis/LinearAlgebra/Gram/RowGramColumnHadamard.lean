import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramTrackedColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramProductPivot
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding

/-! # Per-column Hadamard bound for weighted Gram tables

Let `A` have `N` columns of length `b` with natural row weights `w`,
and suppose each column `i < N` has weighted squared norm bounded by a
nonnegative rational cap `c(i, y)`. Then the weighted Gram determinant
is at most `∏_{i < N} c(i, y)`. In particular, choosing `c(i, y)` to be
the actual diagonal `diagonalValue w A b x i` bounds the determinant by
the product of its diagonal entries.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowGramColumnHadamard

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open TerminalRowGramTrackedColumn (table factor subst_table subst_factor table_zero factor_zero
  table_succ factor_succ pivot_sign factor_sign tracked_column_cap)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (determinantValue subst_determinantValue)
open TerminalRowGramHadamardSchedule (stage_width_succ)
open TerminalRowGramHadamardStep (empty_gram_bound)
open TerminalRowGramProductPivot (weighted_gram_product_pivot)
open TerminalHadamardScalar (rational_power_product rational_power_square power_sign)
open GaussianPositiveRealArithmetic (sign sign_multiply subst_sign)
open RationalArithmetic (multiply subst_multiply multiply_guard guard_congr)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE eq_le)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalScalarDeterminantGaussianEmbedding (product productF subst_product product_zero product_succ)
open RationalGaussianEmbedding (scalarOne)
open RationalDividedPowers (one_squared scalar_one_power)
open RationalSumConstants (multiply_one_right)
open RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every column `i < N` has weighted squared norm at most `c(i, y)`. -/
def columnCaps (w c : PTm 2) (A b N x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0))
      (inst2 c (var 0) (Syn.shift y)))

/-- Every column cap `c(i, y)` for `i < N` is nonnegative. -/
def nonnegCaps (c : PTm 2) (N y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ sign (inst2 c (var 0) (Syn.shift y)))

ipra_subst columnCaps [subst_lt, subst_rationalLE, subst_diagonalValue, subst_inst2,
  Syn.subst_shift, Syn.shift_subst]
ipra_subst nonnegCaps [subst_lt, subst_sign, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem column_cap_at (w c : PTm 2) (A b N x y i : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps w c A b N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) (inst2 c i y) := by
  ipra_elim h at i with [hi] using [columnCaps,subst_rationalLE,subst_diagonalValue,subst_inst2]

theorem nonneg_cap_at (c : PTm 2) (N y i : PTm n)
    (h : Γ ⊢[PRAAx] nonnegCaps c N y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sign (inst2 c i y) := by
  ipra_elim h at i with [hi] using [nonnegCaps,subst_sign,subst_inst2]

private theorem swap_middle (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b c) ≐ multiply b (multiply a c) :=
  (multiply_associative a b c).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative a b) (.eqRefl _)).eqTrans (multiply_associative b a c))

private theorem product_well_formed (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] wellFormed (product t N x) := by
  refine .orE (zero_or_succ N) ?_ ?_
  · exact guard_congr ((congrAp2 (productF t) Prf.hyp0 (.eqRefl x)).eqTrans (product_zero _ _))
      (normalize_well_formed _ _ (le_refl one))
  · exact guard_congr ((congrAp2 (productF t) Prf.hyp0 (.eqRefl x)).eqTrans (product_succ _ _ _))
      (multiply_guard _ _)

private theorem one_mul_product (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] multiply scalarOne (product t N x) ≐ product t N x :=
  (multiply_commutative _ _).eqTrans (multiply_one_right _ (product_well_formed t N x))

/-- Reversed cap body `c(N − (j + 1), y)` for data `pairT N y`. -/
def revCapBody (c : PTm 2) : PTm 2 := inst2 c (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))

/-- Product of the last `j` column caps: `∏_{i < j} c(N − (i + 1), y)`. -/
def suffixProduct (c : PTm 2) (N j y : PTm n) : PTm n := product (revCapBody c) j (pairT N y)

ipra_subst suffixProduct [subst_product, subst_pairT]

private theorem rev_cap_at (c : PTm 2) (N j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (revCapBody c) j (pairT N y) ≐ inst2 c (monus N (succ j)) y := by
  ipra_eval [revCapBody,subst_inst2]
  exact congrInst2 c (congrMonus (fst_pair N y) (.eqRefl _)) (snd_pair N y)

theorem suffix_product_zero (c : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] suffixProduct c N zero y ≐ scalarOne :=
  product_zero (revCapBody c) (pairT N y)

theorem suffix_product_succ (c : PTm 2) (N j y : PTm n) :
    Γ ⊢[PRAAx] suffixProduct c N (succ j) y ≐
      multiply (inst2 c (monus N (succ j)) y) (suffixProduct c N j y) :=
  (product_succ (revCapBody c) j (pairT N y)).eqTrans
    ((multiply_commutative _ _).eqTrans (multiply_congr (rev_cap_at c N j y) (.eqRefl _)))

private theorem suffix_product_sign (c : PTm 2) (N y j : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c N y) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] sign (suffixProduct c N j y) := by
  ipra_induct_upto j (le_QF _ _) using [subst_suffixProduct,subst_sign]
  · exact GaussianPositiveRealArithmetic.sign_congr (suffix_product_zero _ _ _).eqSymm
      (GaussianRationalL1.nonnegative_of_representation _ one one (le_refl one)
        (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one)))
  · ipra_step [ih,hi] with [hNN,hj] using [subst_nonnegCaps,subst_le,subst_suffixProduct,subst_sign]
    have live := Common.monus_succ_lt _ _ (le_trans hi hj)
    exact GaussianPositiveRealArithmetic.sign_congr (suffix_product_succ _ _ _ _).eqSymm
      (sign_multiply _ _ (nonneg_cap_at c _ _ _ hNN live) ih)

private theorem suffix_product_congr_j (c : PTm 2) (N y : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] suffixProduct c N a y ≐ suffixProduct c N b y := by
  ipra_congr (suffixProduct c (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl N, h, .eqRefl y]
    using [subst_suffixProduct]

/-- Reversing the order preserves the rational product of all `N` caps. -/
theorem suffix_product_full (c : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] suffixProduct c N N y ≐ product c N y := by
  have split (j : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
      Γ ⊢[PRAAx] multiply (product c j y) (suffixProduct c N (monus N j) y) ≐
        suffixProduct c N N y := by
    ipra_induct_upto j using [subst_product,subst_suffixProduct,subst_multiply]
    · exact (multiply_congr (product_zero c _) (suffix_product_congr_j c _ _ (monus_zero _))).eqTrans
        (one_mul_product (revCapBody c) _ _)
    · ipra_step [ih,hi] with [hj] using [subst_le,subst_product,subst_suffixProduct,subst_multiply]
      have step := stage_width_succ _ _ (le_trans hi hj)
      have back := (congrMonus (.eqRefl _) step.eqSymm).eqTrans
        (Common.monus_monus_of_le (le_trans (le_succ_self _) (le_trans hi hj)))
      have tail := (suffix_product_congr_j c (Syn.shift N) (Syn.shift y) step).eqTrans
        ((suffix_product_succ c _ _ _).eqTrans (multiply_congr (congrInst2 c back (.eqRefl _)) (.eqRefl _)))
      exact (multiply_congr (product_succ c _ _) (.eqRefl _)).eqTrans
        ((multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) tail.eqSymm).eqTrans ih))
  refine (split N (le_refl _)).eqSymm.eqTrans ?_
  exact (multiply_congr (.eqRefl _) ((suffix_product_congr_j c N y (monus_self N)).eqTrans
    (suffix_product_zero c N y))).eqTrans (multiply_one_right _ (product_well_formed c N y))

private def budget (c : PTm 2) (S N j y : PTm n) : PTm n :=
  multiply (power S j) (suffixProduct c N j y)

ipra_subst budget [subst_multiply, subst_power, subst_suffixProduct]

private theorem budget_zero (c : PTm 2) (S N y : PTm n) :
    Γ ⊢[PRAAx] budget c S N zero y ≐ scalarOne :=
  (multiply_congr (power_zero S) (suffix_product_zero c N y)).eqTrans
    one_squared

private theorem budget_succ (c : PTm 2) (S N j y : PTm n) :
    Γ ⊢[PRAAx] budget c S N (succ j) y ≐
      multiply (multiply S (inst2 c (monus N (succ j)) y)) (budget c S N j y) :=
  (multiply_congr (power_succ S j) (suffix_product_succ c N j y)).eqTrans
    ((multiply_associative _ S _).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_associative S _ _).eqSymm).eqTrans
        (swap_middle _ (multiply S _) _)))

private def suffixBound (w c : PTm 2) (A b N x y j : PTm n) : Fm PTm n :=
  let s := monus N j
  rationalLE (determinantValue w (table w A b N x s) b j x) (budget c (factor w A b N x s) N j y)

ipra_subst suffixBound [subst_rationalLE, subst_determinantValue, subst_table, subst_budget,
  subst_factor, PTm.subst_monus]

private theorem determinant_congr (w : PTm 2) (b j x : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] determinantValue w A b j x ≐ determinantValue w B b j x := by
  ipra_congr (determinantValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h, .eqRefl b, .eqRefl j, .eqRefl x] using [subst_determinantValue]

private theorem suffix_step (w c : PTm 2) (A b N x y j : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c N y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c A b N x y)
    (hj : Γ ⊢[PRAAx] le (succ j) N)
    (previous : Γ ⊢[PRAAx] suffixBound w c A b N x y j) :
    Γ ⊢[PRAAx] suffixBound w c A b N x y (succ j) := by
  let s := monus N (succ j); let t := monus N j
  let B := table w A b N x s; let S := factor w A b N x s
  let d := diagonalValue w B b x zero; let P := budget c S N j y
  let C := inst2 c s y
  have ht : Γ ⊢[PRAAx] t ≐ succ s := stage_width_succ N j hj
  have nextTable : Γ ⊢[PRAAx] table w A b N x t ≐ residualColumns w B b j x :=
    Prf.eqTrans (by
      ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, ht] using [subst_table])
      ((table_succ w A b N x s).eqTrans (by
        ipra_congr (residualColumns w (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl B, .eqRefl b, (congrMonus (.eqRefl N) ht.eqSymm).eqTrans
            (Common.monus_monus_of_le (le_trans (le_succ_self j) hj)), .eqRefl x] using [subst_residualColumns]))
  have nextFactor : Γ ⊢[PRAAx] factor w A b N x t ≐ multiply (multiply d d) S :=
    Prf.eqTrans (by
      ipra_congr (factor w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, ht] using [subst_factor])
      (factor_succ w A b N x s)
  have tail := rationalLE_congr (determinant_congr w b j x nextTable)
    ((multiply_congr ((congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl j) nextFactor).eqTrans
      ((rational_power_product (multiply d d) S j).eqTrans
        (multiply_congr (rational_power_square d j) (.eqRefl _)))) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
    previous
  have pSign : Γ ⊢[PRAAx] sign P :=
    sign_multiply _ _ (power_sign S j (factor_sign w A b N x s))
      (suffix_product_sign c N y j hNN (le_trans (le_succ_self j) hj))
  have sLive := Common.monus_succ_lt N j hj
  have cap := column_cap_at w c A b N x y s hCaps sLive
  have diagCap : Γ ⊢[PRAAx] rationalLE (diagonalValue w B b x zero) (multiply S C) :=
    rationalLE_congr (by
      ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl B, .eqRefl b, .eqRefl x, monus_self s] using [subst_diagonalValue])
      (.eqRefl _) (tracked_column_cap w A b N x s C s sLive (le_refl s) cap)
  exact rationalLE_congr (.eqRefl _) (budget_succ c S N j y).eqSymm
    (weighted_gram_product_pivot w B b j x (multiply S C) P pSign diagCap tail)

/-- **Per-column Hadamard inequality**: if every column `i < N` has nonnegative
cap `c(i, y)` bounding its weighted squared norm, then `det(W) ≤ ∏_{i < N} c(i, y)`. -/
theorem column_weighted_gram_hadamard (w c : PTm 2) (A b N x y : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c N y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c A b N x y) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (product c N y) := by
  have bound (j : PTm n) (hj : Γ ⊢[PRAAx] le j N) : Γ ⊢[PRAAx] suffixBound w c A b N x y j := by
    ipra_induct_upto j (le_QF _ _) using [subst_suffixBound]
    · exact rationalLE_congr (.eqRefl _)
        ((power_zero scalarOne).eqTrans (budget_zero c (factor w A b N x (monus N zero)) N y).eqSymm)
        (empty_gram_bound w (table w A b N x (monus N zero)) b x scalarOne)
    · ipra_step [ih,hi] with [hNN,hCaps,hj] using [subst_le,subst_nonnegCaps,subst_columnCaps,subst_suffixBound]
      exact suffix_step w c _ _ _ _ _ _ hNN hCaps (le_trans hi hj) ih
  refine rationalLE_congr
    (determinant_congr w b N x (Prf.eqTrans (by
      ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_table]) (table_zero w A b N x)))
    ((multiply_congr ((congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl N) (Prf.eqTrans (by
        ipra_congr (factor w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_factor])
        (factor_zero w A b N x))).eqTrans (scalar_one_power N))
      (suffix_product_full c N y)).eqTrans (one_mul_product c N y)) (bound N (le_refl _))

/-- The body `diagonalValue w A b x i` packaged for `product` with data `pairT A (pairT b x)`. -/
def diagBody (w : PTm 2) : PTm 2 :=
  diagonalValue w (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Exact product of the `N` weighted squared column norms. -/
def diagonalProduct (w : PTm 2) (A b N x : PTm n) : PTm n :=
  product (diagBody w) N (pairT A (pairT b x))

ipra_subst diagonalProduct [subst_product, subst_pairT]

private theorem diag_body_at (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagBody w) i (pairT A (pairT b x)) ≐ diagonalValue w A b x i := by
  ipra_eval [diagBody,subst_diagonalValue]

/-- **Exact-diagonal Hadamard inequality**: `det(W) ≤ ∏_{i < N} W_{ii}` with no extra assumptions. -/
theorem diagonal_weighted_gram_hadamard (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (diagonalProduct w A b N x) := by
  refine column_weighted_gram_hadamard w (diagBody w) A b N x (pairT A (pairT b x)) ?_ ?_
  · unfold nonnegCaps
    ipra_enter [_hi] using [subst_pairT]
    exact GaussianPositiveRealArithmetic.sign_congr (diag_body_at w _ _ _ _).eqSymm (pivot_sign w _ _ _ _)
  · unfold columnCaps
    ipra_enter [_hi] using [subst_pairT]
    exact eq_le (rationalEq_of_eq (diag_body_at w _ _ _ _).eqSymm)

#print axioms column_weighted_gram_hadamard
#print axioms diagonal_weighted_gram_hadamard

end LeanProofs.IPRA.Analysis.RowGramColumnHadamard
