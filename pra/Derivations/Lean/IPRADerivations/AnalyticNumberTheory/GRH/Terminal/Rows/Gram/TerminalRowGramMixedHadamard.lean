import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramTrackedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramProductPivot

/-! # Hadamard for the original short columns and their auxiliary completion

The first `r` columns retain their own cap. The remaining columns
retain an independent cap. Fraction-free elimination cancels its
actual pivot factors without replacing either original cap.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowGramTrackedColumn (table factor subst_table subst_factor table_zero factor_zero table_succ
  factor_succ factor_sign tracked_column_cap)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (determinantValue subst_determinantValue)
open TerminalRowGramHadamardSchedule (stage_width_succ)
open TerminalRowGramHadamardStep (empty_gram_bound)
open TerminalRowGramProductPivot (weighted_gram_product_pivot)
open TerminalHadamardScalar (rational_power_product rational_power_square power_sign)
open GaussianPositiveRealArithmetic (sign sign_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ power_canonical)
open RationalGaussianEmbedding (scalarOne embed_multiply embed_one embed_canonical rational_equal_of_embed scalar_recode_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortColumns (w : PTm 2) (A b r x L : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift r) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)) (Syn.shift L))

def auxiliaryColumns (w : PTm 2) (A b N r x M : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift r) (var 0) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)) (Syn.shift M))

ipra_subst shortColumns [subst_lt, subst_rationalLE, subst_diagonalValue, Syn.subst_shift, Syn.shift_subst]
ipra_subst auxiliaryColumns [subst_lt, subst_le, subst_rationalLE, subst_diagonalValue, Syn.subst_shift, Syn.shift_subst]

private theorem short_at (w : PTm 2) (A b r x L i : PTm n)
    (h : Γ ⊢[PRAAx] shortColumns w A b r x L) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) L := by
  have bound : Γ ⊢[PRAAx] lt i r ⟶ rationalLE (diagonalValue w A b x i) L := by
    ipra_simpa_inst [shortColumns, subst_lt, subst_rationalLE, subst_diagonalValue, Fm.subst_imp] using h.allE i
  exact bound.impE hi

private theorem auxiliary_at (w : PTm 2) (A b N r x M i : PTm n)
    (h : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) M := by
  have bound : Γ ⊢[PRAAx] lt i N ⟶ le r i ⟶ rationalLE (diagonalValue w A b x i) M := by
    ipra_simpa_inst [auxiliaryColumns, subst_lt, subst_le, subst_rationalLE, subst_diagonalValue, Fm.subst_imp] using h.allE i
  exact (bound.impE hi).impE hr

private theorem power_count (a : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] power a i ≐ power a j := by
  ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl a, h] using [subst_power]

private theorem determinant_congr (w : PTm 2) (b j x : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] determinantValue w A b j x ≐ determinantValue w B b j x := by
  ipra_congr (determinantValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h, .eqRefl b, .eqRefl j, .eqRefl x] using [subst_determinantValue]

private theorem times_one_left (a : PTm n) (ha : Γ ⊢[PRAAx] RationalNormalForm.wellFormed a) :
    Γ ⊢[PRAAx] multiply scalarOne a ≐ a := by
  have out := (embed_multiply (Γ := Γ) scalarOne a).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr embed_one (.eqRefl _)).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (embed_canonical _)))
  exact (RationalNormalForm.normalize_fixed_point _ (RationalArithmetic.multiply_guard _ _)).eqSymm.eqTrans
    ((scalar_recode_equal _ _ (rational_equal_of_embed _ _ out)).eqTrans (RationalNormalForm.normalize_fixed_point _ ha))

private theorem swap_middle (a b c : PTm n) : Γ ⊢[PRAAx] multiply a (multiply b c) ≐ multiply b (multiply a c) :=
  (multiply_associative a b c).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative a b) (.eqRefl _)).eqTrans (multiply_associative b a c))

private def shortCount (m j : PTm n) : PTm n := monus j m
private def auxCount (m j : PTm n) : PTm n := monus j (shortCount m j)

ipra_subst shortCount [PTm.subst_monus]
ipra_subst auxCount [PTm.subst_monus, subst_shortCount]

private theorem aux_count_of_full (m j : PTm n) (h : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] auxCount m j ≐ m :=
  Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_comm _ _))

private theorem aux_count_of_partial (m j : PTm n) (h : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] auxCount m j ≐ j :=
  (congrMonus (.eqRefl j) h).eqTrans (monus_zero j)

private theorem short_count_succ (m j : PTm n) (h : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] shortCount m (succ j) ≐ succ (shortCount m j) :=
  Common.monus_of_eq ((congrSucc (eq_add_of_le h)).eqTrans (by unfold shortCount; ipra_ring))

private def cohort (L M m j : PTm n) : PTm n :=
  multiply (power L (shortCount m j)) (power M (auxCount m j))

private def budget (S L M m j : PTm n) : PTm n := multiply (power S j) (cohort L M m j)

ipra_subst cohort [subst_multiply, subst_power, subst_shortCount, subst_auxCount]
ipra_subst budget [subst_multiply, subst_power, subst_cohort]

private theorem cohort_short (L M m j : PTm n) (h : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] cohort L M m (succ j) ≐ multiply L (cohort L M m j) := by
  let a := power L (shortCount m j)
  let b := power M (auxCount m j)
  have step := (power_count L (short_count_succ m j h)).eqTrans (power_succ L _)
  have same := power_count M ((aux_count_of_full m (succ j) (le_trans h (le_succ_self _))).eqTrans
    (aux_count_of_full m j h).eqSymm)
  exact (multiply_congr step same).eqTrans ((multiply_associative a L b).eqTrans (swap_middle a L b))

private theorem cohort_aux (L M m j : PTm n) (h : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cohort L M m (succ j) ≐ multiply M (cohort L M m j) := by
  let a := power L (shortCount m j)
  let b := power M (auxCount m j)
  have same := power_count L (h.eqTrans (le_of_lt h).eqSymm)
  have next : Γ ⊢[PRAAx] auxCount m (succ j) ≐ succ (auxCount m j) :=
    (aux_count_of_partial m (succ j) h).eqTrans (congrSucc (aux_count_of_partial m j (le_of_lt h)).eqSymm)
  have step := (power_count M next).eqTrans ((power_succ M _).eqTrans (multiply_commutative b M))
  exact (multiply_congr same step).eqTrans (swap_middle a M b)

private theorem budget_succ (S L M m j C : PTm n)
    (coh : Γ ⊢[PRAAx] cohort L M m (succ j) ≐ multiply C (cohort L M m j)) :
    Γ ⊢[PRAAx] budget S L M m (succ j) ≐ multiply (multiply S C) (budget S L M m j) := by
  let a := power S j
  let b := cohort L M m j
  exact (multiply_congr (power_succ S j) coh).eqTrans
    ((multiply_associative a S (multiply C b)).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_associative S C b).eqSymm).eqTrans
        (swap_middle a (multiply S C) b)))

private theorem budget_zero (S L M m : PTm n) : Γ ⊢[PRAAx] budget S L M m zero ≐ scalarOne := by
  have l : Γ ⊢[PRAAx] power L (shortCount m zero) ≐ scalarOne :=
    (power_count L (zero_le m)).eqTrans (power_zero L)
  have r : Γ ⊢[PRAAx] power M (auxCount m zero) ≐ scalarOne :=
    (power_count M (zero_le _)).eqTrans (power_zero M)
  have h : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarOne : PTm n) :=
    RationalNormalForm.normalize_well_formed _ _ (le_refl one)
  exact (multiply_congr (power_zero S) ((multiply_congr l r).eqTrans (times_one_left scalarOne h))).eqTrans
    (times_one_left scalarOne h)

private def suffixBound (w : PTm 2) (A b N x L M m j : PTm n) : Fm PTm n :=
  let s := monus N j
  rationalLE (determinantValue w (table w A b N x s) b j x) (budget (factor w A b N x s) L M m j)

ipra_subst suffixBound [subst_rationalLE, subst_determinantValue, subst_table, subst_budget, subst_factor, PTm.subst_monus]

private theorem suffix_step (w : PTm 2) (A b N r x L M j : PTm n)
    (short : Γ ⊢[PRAAx] shortColumns w A b r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M)
    (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (hr : Γ ⊢[PRAAx] le r N) (hj : Γ ⊢[PRAAx] le (succ j) N)
    (previous : Γ ⊢[PRAAx] suffixBound w A b N x L M (monus N r) j) :
    Γ ⊢[PRAAx] suffixBound w A b N x L M (monus N r) (succ j) := by
  let m := monus N r
  let s := monus N (succ j)
  let t := monus N j
  let B := table w A b N x s
  let S := factor w A b N x s
  let d := diagonalValue w B b x zero
  let P := budget S L M m j
  have ht : Γ ⊢[PRAAx] t ≐ succ s := stage_width_succ N j hj
  have hjn := le_trans (le_succ_self j) hj
  have width : Γ ⊢[PRAAx] monus N (succ s) ≐ j :=
    (congrMonus (.eqRefl N) ht.eqSymm).eqTrans (Common.monus_monus_of_le hjn)
  have nextTable : Γ ⊢[PRAAx] table w A b N x t ≐ residualColumns w B b j x := by
    have index : Γ ⊢[PRAAx] table w A b N x t ≐ table w A b N x (succ s) := by
      ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, ht] using [subst_table]
    refine index.eqTrans ((table_succ w A b N x s).eqTrans ?_)
    ipra_congr (residualColumns w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl B, .eqRefl b, width, .eqRefl x] using [subst_residualColumns]
  have nextFactor : Γ ⊢[PRAAx] factor w A b N x t ≐ multiply (multiply d d) S := by
    have index : Γ ⊢[PRAAx] factor w A b N x t ≐ factor w A b N x (succ s) := by
      ipra_congr (factor w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, ht] using [subst_factor]
    exact index.eqTrans (factor_succ w A b N x s)
  have rearrange : Γ ⊢[PRAAx] budget (factor w A b N x t) L M m j ≐ multiply (power d (two*j)) P := by
    have pow := (congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl j) nextFactor).eqTrans
      ((rational_power_product (multiply d d) S j).eqTrans (multiply_congr (rational_power_square d j) (.eqRefl _)))
    exact (multiply_congr pow (.eqRefl _)).eqTrans (multiply_associative _ _ _)
  have tail := rationalLE_congr (determinant_congr w b j x nextTable) rearrange previous
  have pSign : Γ ⊢[PRAAx] sign P :=
    sign_multiply _ _ (power_sign S j (factor_sign w A b N x s))
      (sign_multiply _ _ (power_sign L _ hL) (power_sign M _ hM))
  have rankSplit : Γ ⊢[PRAAx] N ≐ r+m := eq_add_of_le hr
  have suffixSplit : Γ ⊢[PRAAx] N ≐ succ j+s := eq_add_of_le hj
  have sLive : Γ ⊢[PRAAx] lt s N :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] succ s+j ≐ succ j+s).eqTrans suffixSplit.eqSymm)
      (le_add_right (succ s) j)
  have use (C : PTm n) (φ : Fm PTm n)
      (cap : φ :: Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x s) C)
      (pay : φ :: Γ ⊢[PRAAx] cohort L M m (succ j) ≐ multiply C (cohort L M m j)) :
      φ :: Γ ⊢[PRAAx] suffixBound w A b N x L M m (succ j) := by
    have track := tracked_column_cap w A b N x s C s sLive.wk (le_refl _) cap
    have e : φ :: Γ ⊢[PRAAx] diagonalValue w B b x (monus s s) ≐ d := by
      ipra_congr (diagonalValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl B, .eqRefl b, .eqRefl x, monus_self s] using [subst_diagonalValue]
    exact rationalLE_congr (.eqRefl _) (budget_succ S L M m j C pay).eqSymm
      (weighted_gram_product_pivot w B b j x (multiply S C) P pSign.wk (rationalLE_congr e (.eqRefl _) track) tail.wk)
  refine .orE (lt_or_le j m) ?_ ?_
  · let Δ := lt j m :: Γ
    have raw : Δ ⊢[PRAAx] le (succ j) m := Prf.hyp0
    have swapped : Δ ⊢[PRAAx] r+m ≐ s+succ j :=
      rankSplit.wk.eqSymm.eqTrans (suffixSplit.wk.eqTrans (add_comm _ _))
    have cutoff : Δ ⊢[PRAAx] le r s :=
      le_of_add_le_add_right (le_congr (.eqRefl _) swapped (add_le_add_left r raw))
    exact use M (lt j m) (auxiliary_at w A b N r x M s aux.wk sLive.wk cutoff)
      (cohort_aux L M m j Prf.hyp0)
  · let Δ := le m j :: Γ
    have raw : Δ ⊢[PRAAx] le m j := Prf.hyp0
    have swapped : Δ ⊢[PRAAx] succ (s+j) ≐ r+m :=
      (by ipra_ring : Δ ⊢[PRAAx] succ (s+j) ≐ succ j+s).eqTrans
        (suffixSplit.wk.eqSymm.eqTrans rankSplit.wk)
    have cutoff : Δ ⊢[PRAAx] lt s r :=
      le_of_add_le_add_right (le_congr (by ipra_ring) swapped (Order.succ_le_succ (add_le_add_left s raw)))
    exact use L (le m j) (short_at w A b r x L s short.wk cutoff) (cohort_short L M m j raw)

private theorem scalar_one_power (j : PTm n) : Γ ⊢[PRAAx] power scalarOne j ≐ scalarOne := by
  have h : Γ ⊢[PRAAx] .all (power scalarOne (var 0) ≐ (scalarOne : PTm (n+1))) := by
    ipra_qfind [subst_power, RationalGaussianEmbedding.subst_scalarOne]
    · exact power_zero scalarOne
    · exact (power_succ scalarOne (var 0)).eqTrans
        ((multiply_congr Prf.hyp0 (.eqRefl _)).eqTrans
          (times_one_left scalarOne (RationalNormalForm.normalize_well_formed _ _ (le_refl one))))
  ipra_simpa_inst [Fm.subst_eq, subst_power, RationalGaussianEmbedding.subst_scalarOne] using h.allE j

/-- Bound the exact weighted Gram determinant of the completion by the
two original squared column caps with their literal multiplicities. -/
theorem mixed_weighted_gram_hadamard (w : PTm 2) (A b N r x L M : PTm n)
    (hr : Γ ⊢[PRAAx] le r N) (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w A b r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (multiply (power L r) (power M (monus N r))) := by
  let m := monus N r
  have ss := short.shift
  have as := aux.shift
  have ls := hL.shift
  have ms := hM.shift
  have rs := hr.shift
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      suffixBound w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L) (Syn.shift M)
        (Syn.shift m) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_suffixBound]
    · refine .impI ?_
      exact (rationalLE_congr (.eqRefl _)
        ((power_zero L).eqTrans (budget_zero (factor w A b N x (monus N zero)) L M m).eqSymm)
        (empty_gram_bound w (table w A b N x (monus N zero)) b x L)).wk
    · refine .impI ?_
      simp only [m, Syn.shift, Fm.shift, subst_shortColumns, subst_auxiliaryColumns,
        GaussianPositiveRealArithmetic.subst_sign, subst_le, PTm.subst_monus] at ss as ls ms rs ⊢
      exact suffix_step w _ _ _ _ _ _ _ (var 0) ss.wk.wk as.wk.wk ls.wk.wk ms.wk.wk rs.wk.wk Prf.hyp0
        (Prf.hyp1.impE (le_trans (le_succ_self _) Prf.hyp0))
  have hit : Γ ⊢[PRAAx] le N N ⟶ suffixBound w A b N x L M m N := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_suffixBound] using all.allE N
  have tableRead : Γ ⊢[PRAAx] table w A b N x (monus N N) ≐ A := by
    have eq : Γ ⊢[PRAAx] table w A b N x (monus N N) ≐ table w A b N x zero := by
      ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_table]
    exact eq.eqTrans (table_zero w A b N x)
  have factorRead : Γ ⊢[PRAAx] factor w A b N x (monus N N) ≐ scalarOne := by
    have eq : Γ ⊢[PRAAx] factor w A b N x (monus N N) ≐ factor w A b N x zero := by
      ipra_congr (factor w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, monus_self N] using [subst_factor]
    exact eq.eqTrans (factor_zero w A b N x)
  have shortRead : Γ ⊢[PRAAx] shortCount m N ≐ r :=
    Common.monus_of_eq ((eq_add_of_le hr).eqTrans (add_comm _ _))
  have auxiliaryRead : Γ ⊢[PRAAx] auxCount m N ≐ m := aux_count_of_full m N (Common.monus_le_self _ _)
  have product : Γ ⊢[PRAAx] budget (factor w A b N x (monus N N)) L M m N ≐
      multiply (power L r) (power M m) :=
    (multiply_congr ((congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl N) factorRead).eqTrans
      (scalar_one_power N)) (multiply_congr (power_count L shortRead) (power_count M auxiliaryRead))).eqTrans
        (times_one_left _ (RationalArithmetic.multiply_guard _ _))
  exact rationalLE_congr (determinant_congr w b N x tableRead) product (hit.impE (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard
