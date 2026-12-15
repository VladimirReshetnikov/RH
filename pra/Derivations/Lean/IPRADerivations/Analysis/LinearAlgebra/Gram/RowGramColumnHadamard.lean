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
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE eq_le)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)
open RationalGaussianEmbedding (scalarOne embed_multiply embed_one embed_canonical
  rational_equal_of_embed scalar_recode_equal subst_scalarOne)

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
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) (inst2 c i y) :=
  Prf.impE (by
    ipra_simpa_inst [columnCaps, subst_lt, subst_rationalLE, subst_diagonalValue, subst_inst2,
      Fm.subst_imp] using h.allE i) hi

theorem nonneg_cap_at (c : PTm 2) (N y i : PTm n)
    (h : Γ ⊢[PRAAx] nonnegCaps c N y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sign (inst2 c i y) :=
  Prf.impE (by
    ipra_simpa_inst [nonnegCaps, subst_lt, subst_sign, subst_inst2, Fm.subst_imp] using h.allE i) hi

private theorem times_one_left (a : PTm n) (ha : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] multiply scalarOne a ≐ a := by
  have out := (embed_multiply (Γ := Γ) scalarOne a).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr embed_one (.eqRefl _)).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (embed_canonical _)))
  exact (normalize_fixed_point _ (multiply_guard _ _)).eqSymm.eqTrans
    ((scalar_recode_equal _ _ (rational_equal_of_embed _ _ out)).eqTrans (normalize_fixed_point _ ha))

private theorem times_one_right (a : PTm n) (ha : Γ ⊢[PRAAx] wellFormed a) :
    Γ ⊢[PRAAx] multiply a scalarOne ≐ a :=
  (multiply_commutative a scalarOne).eqTrans (times_one_left a ha)

private theorem swap_middle (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b c) ≐ multiply b (multiply a c) :=
  (multiply_associative a b c).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative a b) (.eqRefl _)).eqTrans (multiply_associative b a c))

private theorem well_formed_congr {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] wellFormed a) : Γ ⊢[PRAAx] wellFormed b := by
  have fstE : Γ ⊢[PRAAx] fstT a ≐ fstT b := by
    ipra_congr (fstT (var 0) : PTm 1) with [h] using [subst_fstT]
  have p1 : Γ ⊢[PRAAx] (RationalSupMetric.numeratorOf a).pos ≐
      (RationalSupMetric.numeratorOf b).pos := by
    change Γ ⊢[PRAAx] fstT (fstT a) ≐ fstT (fstT b)
    ipra_congr (fstT (var 0) : PTm 1) with [fstE] using [subst_fstT]
  have p2 : Γ ⊢[PRAAx] (RationalSupMetric.numeratorOf a).neg ≐
      (RationalSupMetric.numeratorOf b).neg := by
    change Γ ⊢[PRAAx] sndT (fstT a) ≐ sndT (fstT b)
    ipra_congr (sndT (var 0) : PTm 1) with [fstE] using [subst_sndT]
  have d : Γ ⊢[PRAAx] RationalSupMetric.denominatorOf a ≐
      RationalSupMetric.denominatorOf b := by
    change Γ ⊢[PRAAx] succ (sndT a) ≐ succ (sndT b)
    exact congrSucc (by ipra_congr (sndT (var 0) : PTm 1) with [h] using [subst_sndT])
  have rc : Γ ⊢[PRAAx] RationalSupMetric.rationalCode
      (RationalSupMetric.numeratorOf a) (RationalSupMetric.denominatorOf a) ≐
      RationalSupMetric.rationalCode
        (RationalSupMetric.numeratorOf b) (RationalSupMetric.denominatorOf b) :=
    congrPairT (congrPairT p1 p2) (congrPred d)
  have c1 := h.eqSymm.eqTrans ((Prf.andE₁ ha).eqTrans rc)
  have c2 : Γ ⊢[PRAAx] ((RationalSupMetric.numeratorOf b).pos ≐ zero) ⋎
      ((RationalSupMetric.numeratorOf b).neg ≐ zero) :=
    .orE (Prf.andE₁ (Prf.andE₂ ha))
      (.orI₁ (p1.eqSymm.wk.eqTrans Prf.hyp0)) (.orI₂ (p2.eqSymm.wk.eqTrans Prf.hyp0))
  have c3 := (LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd
      (congrAdd (congrMonus p1 p2) (congrMonus p2 p1)) d).eqSymm.eqTrans
    (Prf.andE₂ (Prf.andE₂ ha))
  exact .andI c1 (.andI c2 c3)

private theorem product_well_formed (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] wellFormed (product t N x) := by
  refine .orE (zero_or_succ N) ?_ ?_
  · have e1 : (N ≐ zero) :: Γ ⊢[PRAAx] product t N x ≐ product t zero x := by
      ipra_congr (product t (var 0) (var 1) : PTm 2) with [Prf.hyp0, .eqRefl x] using [subst_product]
    have e := e1.eqTrans (product_zero t x)
    have wf : (N ≐ zero) :: Γ ⊢[PRAAx] wellFormed (scalarOne : PTm n) :=
      normalize_well_formed _ _ (le_refl one)
    exact well_formed_congr e.eqSymm wf
  · let p := pred N
    have e1 : (N ≐ succ p) :: Γ ⊢[PRAAx] product t N x ≐ product t (succ p) x := by
      ipra_congr (product t (var 0) (var 1) : PTm 2) with [Prf.hyp0, .eqRefl x] using [subst_product]
    have e := e1.eqTrans (product_succ t p x)
    have wf : (N ≐ succ p) :: Γ ⊢[PRAAx] wellFormed (multiply (product t p x) (inst2 t p x)) :=
      multiply_guard _ _
    exact well_formed_congr e.eqSymm wf

/-- Reversed cap body `c(N − (j + 1), y)` for data `pairT N y`. -/
def revCapBody (c : PTm 2) : PTm 2 := inst2 c (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))

/-- Product of the last `j` column caps: `∏_{i < j} c(N − (i + 1), y)`. -/
def suffixProduct (c : PTm 2) (N j y : PTm n) : PTm n := product (revCapBody c) j (pairT N y)

ipra_subst suffixProduct [subst_product, subst_pairT]

private theorem rev_cap_at (c : PTm 2) (N j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (revCapBody c) j (pairT N y) ≐ inst2 c (monus N (succ j)) y := by
  have lhsEq : inst2 (revCapBody c) j (pairT N y) =
      inst2 c (monus (fstT (pairT N y)) (succ j)) (sndT (pairT N y)) := by
    change Syn.subst ![j, pairT N y]
        (inst2 c (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))) = _
    rw [subst_inst2]
    simp only [PTm.subst_monus, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lhsEq]
  ipra_congr (inst2 c (monus (var 0) (succ (var 2))) (var 1) : PTm 3)
    with [fst_pair N y, snd_pair N y, .eqRefl j] using [subst_inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ]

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
  have hs := hNN.shift
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      sign (suffixProduct c (Syn.shift N) (var 0) (Syn.shift y))) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_suffixProduct, subst_sign]
    · have s1 : Γ ⊢[PRAAx] sign (scalarOne : PTm n) :=
        GaussianRationalL1.nonnegative_of_representation _ one one (le_refl one)
          (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
      exact .impI (GaussianPositiveRealArithmetic.sign_congr (suffix_product_zero c N y).eqSymm s1).wk
    · refine .impI ?_
      simp only [Fm.shift, subst_nonnegCaps] at hs
      let Δ := le (succ (var 0)) (Syn.shift N) ::
        (le (var 0) (Syn.shift N) ⟶ sign (suffixProduct c (Syn.shift N) (var 0) (Syn.shift y))) ::
        Γ.map Fm.shift
      have hsucc : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift N) := Prf.hyp0
      have prev := Prf.hyp1.impE (le_trans (le_succ_self (var 0)) hsucc)
      have split := eq_add_of_le hsucc
      have live : Δ ⊢[PRAAx] lt (monus (Syn.shift N) (succ (var 0))) (Syn.shift N) := by
        let s := monus (Syn.shift N) (succ (var 0))
        exact le_congr (.eqRefl _)
          ((by ipra_ring : Δ ⊢[PRAAx] succ s + var 0 ≐ succ (var 0) + s).eqTrans split.eqSymm)
          (le_add_right (succ s) (var 0))
      have termSign := nonneg_cap_at c (Syn.shift N) (Syn.shift y) _ hs.wk.wk live
      exact GaussianPositiveRealArithmetic.sign_congr (suffix_product_succ c _ _ _).eqSymm
        (sign_multiply _ _ termSign prev)
  have hit : Γ ⊢[PRAAx] le j N ⟶ sign (suffixProduct c N j y) := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_suffixProduct, subst_sign] using all.allE j
  exact hit.impE hj

private theorem suffix_product_congr_j (c : PTm 2) (N y : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] suffixProduct c N a y ≐ suffixProduct c N b y := by
  ipra_congr (suffixProduct c (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl N, h, .eqRefl y]
    using [subst_suffixProduct]

/-- Reversing the order preserves the rational product of all `N` caps. -/
theorem suffix_product_full (c : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] suffixProduct c N N y ≐ product c N y := by
  let inv : Fm PTm (n + 1) := le (var 0) (Syn.shift N) ⟶
    multiply (product c (var 0) (Syn.shift y))
      (suffixProduct c (Syn.shift N) (monus (Syn.shift N) (var 0)) (Syn.shift y)) ≐
      suffixProduct c (Syn.shift N) (Syn.shift N) (Syn.shift y)
  have all : Γ ⊢[PRAAx] .all inv := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [inv, Fm.subst_imp, Fm.subst_eq, subst_le, subst_multiply,
      subst_product, subst_suffixProduct, PTm.subst_monus]
    · exact .impI ((multiply_congr (product_zero c _) (suffix_product_congr_j c _ _ (monus_zero _))).eqTrans
        (times_one_left _ (product_well_formed _ _ _)))
    · refine .impI ?_
      let Δ := le (succ (var 0)) (Syn.shift N) :: inv :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift N) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] inv := Prf.hyp1
      have prev := ih.impE (le_trans (le_succ_self (var 0)) hk)
      have hStep := stage_width_succ (Syn.shift N) (var 0) hk
      have hBack : Δ ⊢[PRAAx] monus (Syn.shift N) (succ (monus (Syn.shift N) (succ (var 0)))) ≐ var 0 := by
        apply Common.monus_of_eq
        have sp := eq_add_of_le hk
        ipra_lc natEq sp
      have hSuf : Δ ⊢[PRAAx] suffixProduct c (Syn.shift N) (monus (Syn.shift N) (var 0)) (Syn.shift y) ≐
          multiply (inst2 c (var 0) (Syn.shift y))
            (suffixProduct c (Syn.shift N) (monus (Syn.shift N) (succ (var 0))) (Syn.shift y)) := by
        refine (suffix_product_congr_j c (Syn.shift N) (Syn.shift y) hStep).eqTrans ?_
        refine (suffix_product_succ c (Syn.shift N) (monus (Syn.shift N) (succ (var 0))) (Syn.shift y)).eqTrans ?_
        refine multiply_congr ?_ (.eqRefl _)
        ipra_congr (inst2 c (var 0) (var 1) : PTm 2) with [hBack, .eqRefl (Syn.shift y)] using [subst_inst2]
      refine (multiply_congr (product_succ c (var 0) (Syn.shift y)) (.eqRefl _)).eqTrans ?_
      refine (multiply_associative _ _ _).eqTrans ?_
      exact (multiply_congr (.eqRefl _) hSuf.eqSymm).eqTrans prev
  have hit : Γ ⊢[PRAAx] le N N ⟶
      multiply (product c N y) (suffixProduct c N (monus N N) y) ≐ suffixProduct c N N y := by
    ipra_simpa_inst [inv, Fm.subst_imp, Fm.subst_eq, subst_le, subst_multiply, subst_product,
      subst_suffixProduct, PTm.subst_monus] using all.allE N
  have eq := hit.impE (le_refl N)
  have rhs : Γ ⊢[PRAAx] multiply (product c N y) (suffixProduct c N (monus N N) y) ≐ product c N y :=
    (multiply_congr (.eqRefl (product c N y))
        ((suffix_product_congr_j c N y (monus_self N)).eqTrans (suffix_product_zero c N y))).eqTrans
      (times_one_right (product c N y) (product_well_formed c N y))
  exact eq.eqSymm.eqTrans rhs

private def budget (c : PTm 2) (S N j y : PTm n) : PTm n :=
  multiply (power S j) (suffixProduct c N j y)

ipra_subst budget [subst_multiply, subst_power, subst_suffixProduct]

private theorem budget_zero (c : PTm 2) (S N y : PTm n) :
    Γ ⊢[PRAAx] budget c S N zero y ≐ scalarOne :=
  (multiply_congr (power_zero S) (suffix_product_zero c N y)).eqTrans
    (times_one_left scalarOne (normalize_well_formed _ _ (le_refl one)))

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
  have suffixSplit : Γ ⊢[PRAAx] N ≐ succ j + s := eq_add_of_le hj
  have sLive : Γ ⊢[PRAAx] lt s N :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] succ s + j ≐ succ j + s).eqTrans suffixSplit.eqSymm)
      (le_add_right (succ s) j)
  have cap := column_cap_at w c A b N x y s hCaps sLive
  have diagCap : Γ ⊢[PRAAx] rationalLE (diagonalValue w B b x zero) (multiply S C) :=
    rationalLE_congr (by
      ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl B, .eqRefl b, .eqRefl x, monus_self s] using [subst_diagonalValue])
      (.eqRefl _) (tracked_column_cap w A b N x s C s sLive (le_refl s) cap)
  exact rationalLE_congr (.eqRefl _) (budget_succ c S N j y).eqSymm
    (weighted_gram_product_pivot w B b j x (multiply S C) P pSign diagCap tail)

private theorem scalar_one_power (j : PTm n) : Γ ⊢[PRAAx] power scalarOne j ≐ scalarOne := by
  have h : Γ ⊢[PRAAx] .all (power scalarOne (var 0) ≐ (scalarOne : PTm (n + 1))) := by
    ipra_qfind [subst_power, subst_scalarOne]
    · exact power_zero scalarOne
    · exact (power_succ scalarOne (var 0)).eqTrans
        ((multiply_congr Prf.hyp0 (.eqRefl _)).eqTrans
          (times_one_left scalarOne (normalize_well_formed _ _ (le_refl one))))
  ipra_simpa_inst [Fm.subst_eq, subst_power, subst_scalarOne] using h.allE j

/-- **Per-column Hadamard inequality**: if every column `i < N` has nonnegative
cap `c(i, y)` bounding its weighted squared norm, then `det(W) ≤ ∏_{i < N} c(i, y)`. -/
theorem column_weighted_gram_hadamard (w c : PTm 2) (A b N x y : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c N y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c A b N x y) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (product c N y) := by
  have ns := hNN.shift; have cs := hCaps.shift
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      suffixBound w c (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_suffixBound]
    · exact .impI (rationalLE_congr (.eqRefl _)
        ((power_zero scalarOne).eqTrans (budget_zero c (factor w A b N x (monus N zero)) N y).eqSymm)
        (empty_gram_bound w (table w A b N x (monus N zero)) b x scalarOne)).wk
    · refine .impI ?_
      simp only [Fm.shift, subst_nonnegCaps, subst_columnCaps] at ns cs
      exact suffix_step w c _ _ _ _ _ (var 0) ns.wk.wk cs.wk.wk Prf.hyp0
        (Prf.hyp1.impE (le_trans (le_succ_self (var 0)) Prf.hyp0))
  have hit : Γ ⊢[PRAAx] le N N ⟶ suffixBound w c A b N x y N := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_suffixBound] using all.allE N
  refine rationalLE_congr
    (determinant_congr w b N x (Prf.eqTrans (by
      ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_table]) (table_zero w A b N x)))
    ((multiply_congr ((congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl N) (Prf.eqTrans (by
        ipra_congr (factor w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_factor])
        (factor_zero w A b N x))).eqTrans (scalar_one_power N))
      (suffix_product_full c N y)).eqTrans (times_one_left _ (product_well_formed c N y))) (hit.impE (le_refl N))

/-- The body `diagonalValue w A b x i` packaged for `product` with data `pairT A (pairT b x)`. -/
def diagBody (w : PTm 2) : PTm 2 :=
  diagonalValue w (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Exact product of the `N` weighted squared column norms. -/
def diagonalProduct (w : PTm 2) (A b N x : PTm n) : PTm n :=
  product (diagBody w) N (pairT A (pairT b x))

ipra_subst diagonalProduct [subst_product, subst_pairT]

private theorem diag_body_at (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagBody w) i (pairT A (pairT b x)) ≐ diagonalValue w A b x i := by
  simp only [diagBody, inst2, subst_diagonalValue, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) A (pairT b x)
  ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT b x), tail.fstE, tail.sndE, .eqRefl i] using [subst_diagonalValue]

/-- **Exact-diagonal Hadamard inequality**: `det(W) ≤ ∏_{i < N} W_{ii}` with no extra assumptions. -/
theorem diagonal_weighted_gram_hadamard (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (diagonalProduct w A b N x) := by
  have hNN : Γ ⊢[PRAAx] nonnegCaps (diagBody w) N (pairT A (pairT b x)) := by
    refine .allI (.impI ?_)
    have e := diag_body_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) w
      (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)
    have s := pivot_sign (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) w
      (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)
    simp only [Syn.shift, subst_pairT]
    exact GaussianPositiveRealArithmetic.sign_congr e.eqSymm s
  have hCaps : Γ ⊢[PRAAx] columnCaps w (diagBody w) A b N x (pairT A (pairT b x)) := by
    refine .allI (.impI ?_)
    have e := diag_body_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) w
      (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)
    simp only [Syn.shift, subst_pairT]
    exact eq_le (RationalGaussianEmbedding.rational_equal_of_embed _ _
      (RationalGaussianEmbedding.embed_congr e.eqSymm))
  exact column_weighted_gram_hadamard w (diagBody w) A b N x (pairT A (pairT b x)) hNN hCaps

#print axioms column_weighted_gram_hadamard
#print axioms diagonal_weighted_gram_hadamard

end LeanProofs.IPRA.Analysis.RowGramColumnHadamard
