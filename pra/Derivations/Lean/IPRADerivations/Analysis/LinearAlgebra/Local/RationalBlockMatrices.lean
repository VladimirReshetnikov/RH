import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant

/-!
# Rational Block Matrices and Block-Diagonal Determinants

General-purpose IPRA formalization of submatrices (`subMat`, `tailMat`),
1-step block extension (`extendDiag1`, `extendBlock1`) with multiplication,
unimodularity, and first-block determinant expansion, plus general
horizontal/vertical concatenation (`hcatMat`, `vcatMat`), block-diagonal
matrices (`blockDiagMat`), and block-diagonal determinant multiplicativity
(`determinant_blockDiag`) via shift-permutation conjugation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalBlockMatrices

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_eq_iff embed_congr embed_zero embed_multiply)
open GaussianScalarDeterminant (scalarCellsEqual scalar_det_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_embedding)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision
  (rationalEq_symm rationalEq_trans rationalEq_of_eq rationalEq_recode multiply_eq_zero_left
   multiply_eq_zero_right rationalEq_multiply_one_left rationalEq_multiply_one_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Submatrices and 1-Step Block Extension -/

private def subBody : PTm 3 :=
  cell (fstT (var 2)) (fstT (sndT (var 2)) + var 0) (sndT (sndT (var 2)) + var 1)

def subMat (A r0 c0 M N : PTm n) : PTm n :=
  table subBody M N (pairT A (pairT r0 c0))

ipra_subst subMat [subst_table, subst_pairT]

theorem subMat_at (A r0 c0 M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (subMat A r0 c0 M N) i j ≐ cell A (r0 + i) (c0 + j) := by
  refine (table_lookup subBody M N (pairT A (pairT r0 c0)) i j hi hj).eqTrans ?_
  simp only [subBody, inst3, subst_cell, subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact cell_congr (fst_pair A (pairT r0 c0))
    (congrAdd ((congrFst (snd_pair A (pairT r0 c0))).eqTrans (fst_pair r0 c0)) (.eqRefl i))
    (congrAdd ((congrSnd (snd_pair A (pairT r0 c0))).eqTrans (snd_pair r0 c0)) (.eqRefl j))

def tailMat (A M N : PTm n) : PTm n := subMat A one one M N

ipra_subst tailMat [subst_subMat, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem tailMat_at (A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (tailMat A M N) i j ≐ cell A (succ i) (succ j) :=
  (subMat_at A one one M N i j hi hj).eqTrans
    (cell_congr (.eqRefl A)
      ((add_comm one i).eqTrans ((add_succ i zero).eqTrans (congrSucc (add_zero i))))
      ((add_comm one j).eqTrans ((add_succ j zero).eqTrans (congrSucc (add_zero j)))))

private def extendDiag1Body : PTm 3 :=
  condVal (isEq (var 0) zero)
    (condVal (isEq (var 1) zero) (fstT (var 2)) scalarZero)
    (condVal (isEq (var 1) zero) scalarZero (cell (sndT (var 2)) (pred (var 0)) (pred (var 1))))

def extendDiag1 (d B M N : PTm n) : PTm n := table extendDiag1Body (succ M) (succ N) (pairT d B)

def extendBlock1 (B m : PTm n) : PTm n := extendDiag1 scalarOne B m m

ipra_subst extendDiag1 [subst_table, subst_pairT]
ipra_subst extendBlock1 [subst_extendDiag1, RationalGaussianEmbedding.subst_scalarOne]

theorem extendDiag1_at (d B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ M))
    (hj : Γ ⊢[PRAAx] lt j (succ N)) :
    Γ ⊢[PRAAx] cell (extendDiag1 d B M N) i j ≐
      condVal (isEq i zero) (condVal (isEq j zero) d scalarZero)
        (condVal (isEq j zero) scalarZero (cell B (pred i) (pred j))) := by
  refine (table_lookup extendDiag1Body (succ M) (succ N) (pairT d B) i j hi hj).eqTrans ?_
  simp only [extendDiag1Body, inst3, subst_condVal, subst_isEq, ConciseIPRA.PTm.subst_zero,
    subst_fstT, subst_sndT, RationalGaussianEmbedding.subst_scalarZero, subst_cell, PTm.subst_pred,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (.eqRefl _)
    (condVal_congr (.eqRefl _) (fst_pair d B) (.eqRefl _))
    (condVal_congr (.eqRefl _) (.eqRefl _)
      (cell_congr (snd_pair d B) (.eqRefl _) (.eqRefl _)))

theorem extendDiag1_zero_zero (d B M N : PTm n) :
    Γ ⊢[PRAAx] cell (extendDiag1 d B M N) zero zero ≐ d :=
  (extendDiag1_at d B M N zero zero (Order.lt_succ_of_le (zero_le M))
    (Order.lt_succ_of_le (zero_le N))).eqTrans
    ((condVal_one (isEq_self zero)).eqTrans (condVal_one (isEq_self zero)))

theorem extendDiag1_zero_succ (d B M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (extendDiag1 d B M N) zero (succ j) ≐ scalarZero :=
  (extendDiag1_at d B M N zero (succ j) (Order.lt_succ_of_le (zero_le M))
    (Order.succ_le_succ hj)).eqTrans
    ((condVal_one (isEq_self zero)).eqTrans (condVal_zero (isEq_of_ne (.impI (succ_ne_zero Prf.hyp0)))))

theorem extendDiag1_succ_zero (d B M N i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] cell (extendDiag1 d B M N) (succ i) zero ≐ scalarZero :=
  (extendDiag1_at d B M N (succ i) zero (Order.succ_le_succ hi)
    (Order.lt_succ_of_le (zero_le N))).eqTrans
    ((condVal_zero (isEq_of_ne (.impI (succ_ne_zero Prf.hyp0)))).eqTrans (condVal_one (isEq_self zero)))

theorem extendDiag1_succ_succ (d B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (extendDiag1 d B M N) (succ i) (succ j) ≐ cell B i j := by
  have b0 := (extendDiag1_at d B M N (succ i) (succ j) (Order.succ_le_succ hi)
    (Order.succ_le_succ hj)).eqTrans
    ((condVal_zero (isEq_of_ne (.impI (succ_ne_zero Prf.hyp0)))).eqTrans
      (condVal_zero (isEq_of_ne (.impI (succ_ne_zero Prf.hyp0)))))
  exact b0.eqTrans (cell_congr (.eqRefl B) (pred_succ i) (pred_succ j))

theorem integralRect_extendBlock1 (p B m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B m m) :
    Γ ⊢[PRAAx] integralRect p (extendBlock1 B m) (succ m) (succ m) := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hB] using [subst_integral, subst_cell, subst_extendBlock1,
    AnalyticNumberTheory.Fermat.subst_prime, subst_integralRect]
  ipra_scope [i, j] _ _ shifting [B, m]
  ipra_cases (zero_or_succ i) as [iz, isuc] with [hi, hj, hp, hB]
  · ipra_cases (zero_or_succ j) as [jz, jsuc] with [iz, hj, hp]
    · exact integral_congr (.eqRefl _) ((cell_congr (.eqRefl _) iz jz).eqTrans
        (extendDiag1_zero_zero scalarOne B' m' m')).eqSymm (integral_one _ hp)
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact integral_congr (.eqRefl _) ((cell_congr (.eqRefl _) iz jsuc).eqTrans
        (extendDiag1_zero_succ scalarOne B' m' m' _ hj')).eqSymm (integral_zero _ hp)
  · have hi' := Order.le_of_lt_succ (lt_congr isuc (.eqRefl _) hi)
    ipra_cases (zero_or_succ j) as [jz, jsuc] with [isuc, hi', hj, hp, hB]
    · exact integral_congr (.eqRefl _) ((cell_congr (.eqRefl _) isuc jz).eqTrans
        (extendDiag1_succ_zero scalarOne B' m' m' _ hi')).eqSymm (integral_zero _ hp)
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact integral_congr (.eqRefl _) ((cell_congr (.eqRefl _) isuc jsuc).eqTrans
        (extendDiag1_succ_succ scalarOne B' m' m' _ _ hi' hj')).eqSymm (integralRect_at hB hi' hj')

theorem wellFormedRect_extendBlock1 (B m : PTm n) (hB : Γ ⊢[PRAAx] wellFormedRect B m m) :
    Γ ⊢[PRAAx] wellFormedRect (extendBlock1 B m) (succ m) (succ m) := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] with [hB] using [RationalNormalForm.subst_wellFormed, subst_cell,
    subst_extendBlock1, subst_wellFormedRect]
  ipra_scope [i, j] _ _ shifting [B, m]
  ipra_cases (zero_or_succ i) as [iz, isuc] with [hi, hj, hB]
  · ipra_cases (zero_or_succ j) as [jz, jsuc] with [iz, hj]
    · exact wellFormed_congr ((cell_congr (.eqRefl _) iz jz).eqTrans
        (extendDiag1_zero_zero scalarOne B' m' m')) wellFormed_scalarOne
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact wellFormed_congr ((cell_congr (.eqRefl _) iz jsuc).eqTrans
        (extendDiag1_zero_succ scalarOne B' m' m' _ hj')) wellFormed_scalarZero
  · have hi' := Order.le_of_lt_succ (lt_congr isuc (.eqRefl _) hi)
    ipra_cases (zero_or_succ j) as [jz, jsuc] with [isuc, hi', hj, hB]
    · exact wellFormed_congr ((cell_congr (.eqRefl _) isuc jz).eqTrans
        (extendDiag1_succ_zero scalarOne B' m' m' _ hi')) wellFormed_scalarZero
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact wellFormed_congr ((cell_congr (.eqRefl _) isuc jsuc).eqTrans
        (extendDiag1_succ_succ scalarOne B' m' m' _ _ hi' hj')) (wellFormedRect_at hB hi' hj')

private theorem identityMat_succ_succ {m i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (identityMat (succ m)) (succ i) (succ j) ≐ cell (identityMat m) i j := by
  ipra_cases (eq_or_ne i j) as [h, hne] with [hi, hj]
  · exact (identityMat_diag _ _ _ (Order.succ_le_succ hi) (Order.succ_le_succ hj)
      (congrSucc h)).eqTrans (identityMat_diag _ _ _ hi hj h).eqSymm
  · exact (identityMat_off _ _ _ (Order.succ_le_succ hi) (Order.succ_le_succ hj)
      (.impI (hne.wk.impE (succ_inj Prf.hyp0)))).eqTrans (identityMat_off _ _ _ hi hj hne).eqSymm

/-- Characterize a one-step extension by its corner, border and remaining entries. -/
private theorem cell_eq_extendBlock1 {A B m i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m))
    (h00 : Γ ⊢[PRAAx] cell A zero zero ≐ scalarOne)
    (h0s : ∀ {Δ : List (Fm PTm n)} {y : PTm n}, (Δ ⊢[PRAAx] lt y m) →
      (Δ ⊢[PRAAx] cell A zero (succ y) ≐ scalarZero))
    (hs0 : ∀ {Δ : List (Fm PTm n)} {x : PTm n}, (Δ ⊢[PRAAx] lt x m) →
      (Δ ⊢[PRAAx] cell A (succ x) zero ≐ scalarZero))
    (hss : ∀ {Δ : List (Fm PTm n)} {x y : PTm n}, (Δ ⊢[PRAAx] lt x m) → (Δ ⊢[PRAAx] lt y m) →
      (Δ ⊢[PRAAx] cell A (succ x) (succ y) ≐ cell B x y)) :
    Γ ⊢[PRAAx] cell A i j ≐ cell (extendBlock1 B m) i j := by
  ipra_cases (zero_or_succ i) as [iz, isuc] with [hi, hj]
  · ipra_cases (zero_or_succ j) as [jz, jsuc] with [iz, hj]
    · ipra_rw [iz, jz] using [subst_cell]
      exact h00.wk.wk.eqTrans (extendDiag1_zero_zero _ _ _ _).eqSymm
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      ipra_rw [iz, jsuc] using [subst_cell]
      exact (h0s hj').eqTrans (extendDiag1_zero_succ _ _ _ _ _ hj').eqSymm
  · have hi' := Order.le_of_lt_succ (lt_congr isuc (.eqRefl _) hi)
    ipra_cases (zero_or_succ j) as [jz, jsuc] with [isuc, hi', hj]
    · ipra_rw [isuc, jz] using [subst_cell]
      exact (hs0 hi').eqTrans (extendDiag1_succ_zero _ _ _ _ _ hi').eqSymm
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      ipra_rw [isuc, jsuc] using [subst_cell]
      exact (hss hi' hj').eqTrans (extendDiag1_succ_succ _ _ _ _ _ _ hi' hj').eqSymm

theorem extendBlock1_identity (m : PTm n) :
    Γ ⊢[PRAAx] matEq (extendBlock1 (identityMat m) m) (identityMat (succ m)) (succ m) (succ m) := by
  refine matEq_symm ?_
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_extendBlock1, subst_identityMat]
  refine rationalEq_of_eq (cell_eq_extendBlock1 hi hj ?_ ?_ ?_ ?_)
  · exact identityMat_diag _ _ _ (Order.lt_succ_of_le (zero_le _))
      (Order.lt_succ_of_le (zero_le _)) (.eqRefl zero)
  · intro Δ j hj
    exact identityMat_off _ _ _ (Order.lt_succ_of_le (zero_le _)) (Order.succ_le_succ hj)
      (.impI (succ_ne_zero Prf.hyp0.eqSymm))
  · intro Δ i hi
    exact identityMat_off _ _ _ (Order.succ_le_succ hi) (Order.lt_succ_of_le (zero_le _))
      (.impI (succ_ne_zero Prf.hyp0))
  · intro Δ i j hi hj
    exact identityMat_succ_succ hi hj

/-- The successor case of the suffix rule. The first term is zero and
the remaining terms agree after removing the leading row and column. -/
private theorem matMul_cell_tail {A B C D M K N P Q i j r s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hr : Γ ⊢[PRAAx] lt r P) (hs : Γ ⊢[PRAAx] lt s Q)
    (h0 : Γ ⊢[PRAAx] multiply (cell A i zero) (cell B zero j) ≐ scalarZero)
    (tail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (succ (var 0)))
        (cell (Syn.shift B) (succ (var 0)) (Syn.shift j)) ≐
      multiply (cell (Syn.shift C) (Syn.shift r) (var 0)) (cell (Syn.shift D) (var 0) (Syn.shift s)))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M (succ K) N) i j) (cell (matMul C D P K Q) r s) := by
  have len := ((succ_add (Γ := Γ) zero K).eqTrans (congrSucc (zero_add K))).eqSymm
  refine rationalEq_trans (rationalEq_of_eq (cell_congr
    (matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) len (.eqRefl _)) (.eqRefl _) (.eqRefl _))) ?_
  refine matMul_cell_suffix hi hj hr hs ?_ ?_
  · ipra_enter [hk] with [h0] using [subst_cell, subst_multiply, RationalGaussianEmbedding.subst_scalarZero]
    ipra_rw [Order.eq_zero_of_lt_one hk] using [subst_cell, subst_multiply]
    exact h0
  · ipra_enter [hk] using [subst_cell, subst_multiply]
    refine Prf.eqTrans ?_ (tail.allOpen.wk.impE hk)
    exact multiply_congr
      (cell_congr (.eqRefl _) (.eqRefl _) ((succ_add zero _).eqTrans (congrSucc (zero_add _))))
      (cell_congr (.eqRefl _) ((succ_add zero _).eqTrans (congrSucc (zero_add _))) (.eqRefl _))

private theorem extendDiag1_mul_row {s A B M K N j : PTm n} (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matMul (extendDiag1 s A M K) B (succ M) (succ K) N) zero j ≐
      multiply s (cell B zero j) := by
  refine (matMul_cell_single (Order.lt_succ_of_le (zero_le _)) hj
    (Order.lt_succ_of_le (zero_le _)) ?_).eqTrans
    (multiply_congr (extendDiag1_zero_zero _ _ _ _) (.eqRefl _))
  ipra_enter [hk, hne] using [subst_extendDiag1]
  refine multiply_eq_zero_left (rationalEq_of_eq ?_)
  exact (extendDiag1_at _ _ _ _ _ _ (Order.lt_succ_of_le (zero_le _)) hk).eqTrans
    ((condVal_one (isEq_self zero)).eqTrans (condVal_zero (isEq_of_ne hne)))

private theorem mul_extendDiag1_col {t A B M K N i : PTm n} (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] cell (matMul A (extendDiag1 t B K N) M (succ K) (succ N)) i zero ≐
      multiply (cell A i zero) t := by
  refine (matMul_cell_single hi (Order.lt_succ_of_le (zero_le _))
    (Order.lt_succ_of_le (zero_le _)) ?_).eqTrans
    (multiply_congr (.eqRefl _) (extendDiag1_zero_zero _ _ _ _))
  ipra_enter [hk, hne] using [subst_extendDiag1]
  refine multiply_eq_zero_right (rationalEq_of_eq ?_)
  exact (extendDiag1_at _ _ _ _ _ _ hk (Order.lt_succ_of_le (zero_le _))).eqTrans
    ((condVal_zero (isEq_of_ne hne)).eqTrans (condVal_one (isEq_self zero)))

/-- Rectangular one-step extensions multiply blockwise. The corner may use
any code for the product, so an identity factor needs no recoding. -/
theorem matMul_extendDiag1 {s t d A B M K N : PTm n}
    (corner : Γ ⊢[PRAAx] rationalEq (multiply s t) d) :
    Γ ⊢[PRAAx] matEq (matMul (extendDiag1 s A M K) (extendDiag1 t B K N) (succ M) (succ K) (succ N))
      (extendDiag1 d (matMul A B M K N) M N) (succ M) (succ N) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [corner] using [subst_cell, subst_rationalEq, subst_multiply,
    subst_extendDiag1, subst_matMul]
  ipra_scope [i, j] _ _
  ipra_cases (zero_or_succ i) as [iz, isuc] with [hi, hj, corner]
  · ipra_cases (zero_or_succ j) as [jz, jsuc] with [iz, hj, corner]
    · ipra_rw [iz, jz] using [subst_cell, subst_rationalEq]
      exact rationalEq_of_lookups
        ((extendDiag1_mul_row (Order.lt_succ_of_le (zero_le _))).eqTrans
          (multiply_congr (.eqRefl _) (extendDiag1_zero_zero _ _ _ _)))
        (extendDiag1_zero_zero _ _ _ _) corner
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      ipra_rw [iz, jsuc] using [subst_cell, subst_rationalEq]
      exact rationalEq_of_eq ((extendDiag1_mul_row (Order.succ_le_succ hj')).eqTrans
        ((multiply_eq_zero_right (rationalEq_of_eq (extendDiag1_zero_succ _ _ _ _ _ hj'))).eqTrans
          (extendDiag1_zero_succ _ _ _ _ _ hj').eqSymm))
  · have hi' := Order.le_of_lt_succ (lt_congr isuc (.eqRefl _) hi)
    ipra_cases (zero_or_succ j) as [jz, jsuc] with [isuc, hi', hj]
    · ipra_rw [isuc, jz] using [subst_cell, subst_rationalEq]
      exact rationalEq_of_eq ((mul_extendDiag1_col (Order.succ_le_succ hi')).eqTrans
        ((multiply_eq_zero_left (rationalEq_of_eq (extendDiag1_succ_zero _ _ _ _ _ hi'))).eqTrans
          (extendDiag1_succ_zero _ _ _ _ _ hi').eqSymm))
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      ipra_rw [isuc, jsuc] using [subst_cell, subst_rationalEq]
      refine rationalEq_trans ?_ (rationalEq_of_eq (extendDiag1_succ_succ _ _ _ _ _ _ hi' hj').eqSymm)
      refine matMul_cell_tail (Order.succ_le_succ hi') (Order.succ_le_succ hj') hi' hj'
        (multiply_eq_zero_left (rationalEq_of_eq (extendDiag1_succ_zero _ _ _ _ _ hi'))) ?_
      ipra_enter [hk] with [hi', hj'] using [subst_cell, subst_multiply, subst_extendDiag1]
      exact multiply_congr (extendDiag1_succ_succ _ _ _ _ _ _ hi' hk)
        (extendDiag1_succ_succ _ _ _ _ _ _ hk hj')

theorem matMul_extendBlock1_left (U d B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendBlock1 U M) (extendDiag1 d B M N) (succ M) (succ M) (succ N))
      (extendDiag1 d (matMul U B M M N) M N) (succ M) (succ N) :=
  matMul_extendDiag1 (rationalEq_multiply_one_left d)

theorem matMul_extendBlock1_right (d B U M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendDiag1 d B M N) (extendBlock1 U N) (succ M) (succ N) (succ N))
      (extendDiag1 d (matMul B U M N N) M N) (succ M) (succ N) :=
  matMul_extendDiag1 (rationalEq_multiply_one_right d)

theorem extendBlock1_mul (U V m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendBlock1 U m) (extendBlock1 V m) (succ m) (succ m) (succ m))
      (extendBlock1 (matMul U V m m m) m) (succ m) (succ m) :=
  matMul_extendBlock1_left U scalarOne V m m

theorem extendBlock1_congr_matEq {A B m : PTm n} (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matEq (extendBlock1 A m) (extendBlock1 B m) (succ m) (succ m) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [h] using [subst_matEq, subst_cell, subst_rationalEq, subst_extendBlock1]
  ipra_scope [i, j] _ _ shifting [A, B, m]
  ipra_cases (zero_or_succ i) as [iz, isuc] with [hi, hj, h]
  · ipra_cases (zero_or_succ j) as [jz, jsuc] with [iz, hj]
    · exact rationalEq_of_eq (((cell_congr (.eqRefl _) iz jz).eqTrans
        (extendDiag1_zero_zero scalarOne A' m' m')).eqTrans
        ((cell_congr (.eqRefl _) iz jz).eqTrans (extendDiag1_zero_zero scalarOne B' m' m')).eqSymm)
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact rationalEq_of_eq (((cell_congr (.eqRefl _) iz jsuc).eqTrans
        (extendDiag1_zero_succ scalarOne A' m' m' _ hj')).eqTrans
        ((cell_congr (.eqRefl _) iz jsuc).eqTrans (extendDiag1_zero_succ scalarOne B' m' m' _ hj')).eqSymm)
  · have hi' := Order.le_of_lt_succ (lt_congr isuc (.eqRefl _) hi)
    ipra_cases (zero_or_succ j) as [jz, jsuc] with [isuc, hi', hj, h]
    · exact rationalEq_of_eq (((cell_congr (.eqRefl _) isuc jz).eqTrans
        (extendDiag1_succ_zero scalarOne A' m' m' _ hi')).eqTrans
        ((cell_congr (.eqRefl _) isuc jz).eqTrans (extendDiag1_succ_zero scalarOne B' m' m' _ hi')).eqSymm)
    · have hj' := Order.le_of_lt_succ (lt_congr jsuc (.eqRefl _) hj)
      exact rationalEq_of_lookups
        ((cell_congr (.eqRefl _) isuc jsuc).eqTrans (extendDiag1_succ_succ scalarOne A' m' m' _ _ hi' hj'))
        ((cell_congr (.eqRefl _) isuc jsuc).eqTrans (extendDiag1_succ_succ scalarOne B' m' m' _ _ hi' hj'))
        (matEq_at h hi' hj')

theorem unimodular_extendBlock1 (p U V m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hu : Γ ⊢[PRAAx] unimodular p U V m) :
    Γ ⊢[PRAAx] unimodular p (extendBlock1 U m) (extendBlock1 V m) (succ m) := by
  have inv {X Y : PTm n} (h : Γ ⊢[PRAAx] matEq (matMul X Y m m m) (identityMat m) m m) :
      Γ ⊢[PRAAx] matEq (matMul (extendBlock1 X m) (extendBlock1 Y m) (succ m) (succ m) (succ m))
        (identityMat (succ m)) (succ m) (succ m) :=
    matEq_trans (extendBlock1_mul X Y m)
      (matEq_trans (extendBlock1_congr_matEq h) (extendBlock1_identity m))
  exact .andI (integralRect_extendBlock1 p U m hp hu.andE₁)
    (.andI (integralRect_extendBlock1 p V m hp hu.andE₂.andE₁)
      (.andI (inv hu.andE₂.andE₂.andE₁) (inv hu.andE₂.andE₂.andE₂)))

theorem determinant_extendDiag1 (d B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (extendDiag1 d B m m) (succ m))
      (RationalArithmetic.multiply d (determinant B m)) := by
  let E := extendDiag1 d B m m
  let ME := matrix E (succ m) (succ m)
  have hz : Γ ⊢[PRAAx] AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.zeroAfterFirstColumn ME m zero := by
    unfold AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.zeroAfterFirstColumn
    ipra_enter [hj] using [E, ME, subst_matrix, subst_extendDiag1, subst_cell, subst_qzero]
    exact (matrix_lookup _ _ _ _ _ (Order.lt_succ_of_le (zero_le _)) (Order.succ_le_succ hj)).eqTrans
      ((embed_congr (extendDiag1_zero_succ _ _ _ _ _ hj)).eqTrans embed_zero)
  have hblk := AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.scalar_det_first_block ME m hz
  have h00 : Γ ⊢[PRAAx] cell ME zero zero ≐ embed d :=
    (matrix_lookup E (succ m) (succ m) zero zero
      (Order.lt_succ_of_le (zero_le m)) (Order.lt_succ_of_le (zero_le m))).eqTrans
      (embed_congr (extendDiag1_zero_zero d B m m))
  have hcells : Γ ⊢[PRAAx]
      scalarCellsEqual (AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.tailTable ME m)
        (matrix B m m) m := by
    unfold scalarCellsEqual GaussianScalarDeterminant.scalarRowEqual
    ipra_enter [hi, hj] using [E, ME, subst_matrix, subst_extendDiag1, subst_cell,
      AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.subst_tailTable]
    refine GaussianRationalValueEquality.equal_values_of_recode_equal _ _
      (GaussianTranslatedNonconstant.recode_congr ?_)
    refine (AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.tail_lookup _ _ _ _ hi hj).eqTrans ?_
    refine (matrix_lookup _ _ _ _ _ (Order.succ_le_succ hi) (Order.succ_le_succ hj)).eqTrans ?_
    exact (embed_congr (extendDiag1_succ_succ _ _ _ _ _ _ hi hj)).eqTrans
      (matrix_lookup _ _ _ _ _ hi hj).eqSymm
  have hdetTail := (scalar_det_congr _ _ m hcells).eqTrans (determinant_embedding B m).eqSymm
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding E (succ m)).eqTrans
    (hblk.eqTrans ((qmul_congr h00 hdetTail).eqTrans (embed_multiply d (determinant B m)).eqSymm)))

theorem determinant_extendBlock1 (B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (extendBlock1 B m) (succ m)) (determinant B m) :=
  rationalEq_trans (determinant_extendDiag1 scalarOne B m)
    (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_left (determinant B m)))
      (rationalEq_recode _))

/-! ## Section 2: Horizontal/Vertical Concatenation, Block-Diagonal Matrices & Determinants -/

private def hcatBody : PTm 3 :=
  condVal (isLt (var 1) (fstT (var 2)))
    (cell (fstT (sndT (var 2))) (var 0) (var 1))
    (cell (sndT (sndT (var 2))) (var 0) (monus (var 1) (fstT (var 2))))

def hcatMat (A B M P Q : PTm n) : PTm n := table hcatBody M (P + Q) (pairT P (pairT A B))

ipra_subst hcatMat [subst_table, subst_pairT, PTm.subst_add]

theorem hcatMat_at (A B M P Q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j (P + Q)) :
    Γ ⊢[PRAAx] cell (hcatMat A B M P Q) i j ≐
      condVal (isLt j P) (cell A i j) (cell B i (monus j P)) := by
  refine (table_lookup hcatBody M (P + Q) (pairT P (pairT A B)) i j hi hj).eqTrans ?_
  simp only [hcatBody, inst3, subst_condVal, subst_isLt, subst_cell, subst_fstT, subst_sndT,
    PTm.subst_monus, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hP := fst_pair (Γ := Γ) P (pairT A B)
  have hA := (congrFst (snd_pair (Γ := Γ) P (pairT A B))).eqTrans (fst_pair A B)
  have hB := (congrSnd (snd_pair (Γ := Γ) P (pairT A B))).eqTrans (snd_pair A B)
  exact condVal_congr (isLt_congr (.eqRefl j) hP)
    (cell_congr hA (.eqRefl i) (.eqRefl j))
    (cell_congr hB (.eqRefl i) (congrMonus (.eqRefl j) hP))

theorem hcatMat_left (A B M P Q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] cell (hcatMat A B M P Q) i j ≐ cell A i j :=
  (hcatMat_at A B M P Q i j hi (Order.lt_add_right Q hj)).eqTrans (condVal_one (isLt_of_lt hj))

theorem hcatMat_right (A B M P Q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hpj : Γ ⊢[PRAAx] le P j) (hj : Γ ⊢[PRAAx] lt j (P + Q)) :
    Γ ⊢[PRAAx] cell (hcatMat A B M P Q) i j ≐ cell B i (monus j P) :=
  (hcatMat_at A B M P Q i j hi hj).eqTrans (condVal_zero (isLt_of_le hpj))

theorem integralRect_hcatMat (p A B M P Q : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A M P) (hB : Γ ⊢[PRAAx] integralRect p B M Q) :
    Γ ⊢[PRAAx] integralRect p (hcatMat A B M P Q) M (P + Q) := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_integralRect, subst_integral, subst_cell, subst_hcatMat]
  ipra_scope [_, j] _ _ shifting [P]
  ipra_cases (lt_or_le j P') as [left, right] with [hi, hj, hA, hB]
  · exact integral_congr (.eqRefl _) (hcatMat_left _ _ _ _ _ _ _ hi left).eqSymm
      (integralRect_at hA hi left)
  · exact integral_congr (.eqRefl _) (hcatMat_right _ _ _ _ _ _ _ hi right hj).eqSymm
      (integralRect_at hB hi (Order.monus_lt_of_le_of_lt_add right hj))

private def vcatBody : PTm 3 :=
  condVal (isLt (var 0) (fstT (var 2)))
    (cell (fstT (sndT (var 2))) (var 0) (var 1))
    (cell (sndT (sndT (var 2))) (monus (var 0) (fstT (var 2))) (var 1))

def vcatMat (A B P Q N : PTm n) : PTm n := table vcatBody (P + Q) N (pairT P (pairT A B))

ipra_subst vcatMat [subst_table, subst_pairT, PTm.subst_add]

theorem vcatMat_at (A B P Q N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (P + Q)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (vcatMat A B P Q N) i j ≐
      condVal (isLt i P) (cell A i j) (cell B (monus i P) j) := by
  refine (table_lookup vcatBody (P + Q) N (pairT P (pairT A B)) i j hi hj).eqTrans ?_
  simp only [vcatBody, inst3, subst_condVal, subst_isLt, subst_cell, subst_fstT, subst_sndT,
    PTm.subst_monus, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hP := fst_pair (Γ := Γ) P (pairT A B)
  have hA := (congrFst (snd_pair (Γ := Γ) P (pairT A B))).eqTrans (fst_pair A B)
  have hB := (congrSnd (snd_pair (Γ := Γ) P (pairT A B))).eqTrans (snd_pair A B)
  exact condVal_congr (isLt_congr (.eqRefl i) hP)
    (cell_congr hA (.eqRefl i) (.eqRefl j))
    (cell_congr hB (congrMonus (.eqRefl i) hP) (.eqRefl j))

theorem vcatMat_top (A B P Q N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i P) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (vcatMat A B P Q N) i j ≐ cell A i j :=
  (vcatMat_at A B P Q N i j (Order.lt_add_right Q hi) hj).eqTrans (condVal_one (isLt_of_lt hi))

theorem vcatMat_bot (A B P Q N i j : PTm n)
    (hpi : Γ ⊢[PRAAx] le P i) (hi : Γ ⊢[PRAAx] lt i (P + Q)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (vcatMat A B P Q N) i j ≐ cell B (monus i P) j :=
  (vcatMat_at A B P Q N i j hi hj).eqTrans (condVal_zero (isLt_of_le hpi))

theorem integralRect_vcatMat (p A B P Q N : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A P N) (hB : Γ ⊢[PRAAx] integralRect p B Q N) :
    Γ ⊢[PRAAx] integralRect p (vcatMat A B P Q N) (P + Q) N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_integralRect, subst_integral, subst_cell, subst_vcatMat]
  ipra_scope [i, _] _ _ shifting [P]
  ipra_cases (lt_or_le i P') as [top, bottom] with [hi, hj, hA, hB]
  · exact integral_congr (.eqRefl _) (vcatMat_top _ _ _ _ _ _ _ top hj).eqSymm
      (integralRect_at hA top hj)
  · exact integral_congr (.eqRefl _) (vcatMat_bot _ _ _ _ _ _ _ bottom hi hj).eqSymm
      (integralRect_at hB (Order.monus_lt_of_le_of_lt_add bottom hi) hj)

private def blockDiagBody : PTm 3 :=
  condVal (isLt (var 0) (fstT (var 2)))
    (condVal (isLt (var 1) (fstT (var 2)))
      (cell (fstT (sndT (var 2))) (var 0) (var 1)) scalarZero)
    (condVal (isLt (var 1) (fstT (var 2)))
      scalarZero (cell (sndT (sndT (var 2))) (monus (var 0) (fstT (var 2))) (monus (var 1) (fstT (var 2)))))

def blockDiagMat (A B p q : PTm n) : PTm n :=
  table blockDiagBody (p + q) (p + q) (pairT p (pairT A B))

ipra_subst blockDiagMat [subst_table, subst_pairT, PTm.subst_add]

theorem blockDiagMat_at (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐
      condVal (isLt i p) (condVal (isLt j p) (cell A i j) scalarZero)
        (condVal (isLt j p) scalarZero (cell B (monus i p) (monus j p))) := by
  refine (table_lookup blockDiagBody (p + q) (p + q) (pairT p (pairT A B)) i j hi hj).eqTrans ?_
  simp only [blockDiagBody, inst3, subst_condVal, subst_isLt, subst_cell, subst_fstT, subst_sndT,
    PTm.subst_monus, RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hp := fst_pair (Γ := Γ) p (pairT A B)
  have hA := (congrFst (snd_pair (Γ := Γ) p (pairT A B))).eqTrans (fst_pair A B)
  have hB := (congrSnd (snd_pair (Γ := Γ) p (pairT A B))).eqTrans (snd_pair A B)
  exact condVal_congr (isLt_congr (.eqRefl i) hp)
    (condVal_congr (isLt_congr (.eqRefl j) hp) (cell_congr hA (.eqRefl i) (.eqRefl j)) (.eqRefl _))
    (condVal_congr (isLt_congr (.eqRefl j) hp) (.eqRefl _)
      (cell_congr hB (congrMonus (.eqRefl i) hp) (congrMonus (.eqRefl j) hp)))

theorem blockDiagMat_tl (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ cell A i j :=
  (blockDiagMat_at A B p q i j (Order.lt_add_right q hi) (Order.lt_add_right q hj)).eqTrans
    ((condVal_one (isLt_of_lt hi)).eqTrans (condVal_one (isLt_of_lt hj)))

theorem blockDiagMat_tr (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i p) (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ scalarZero :=
  (blockDiagMat_at A B p q i j (Order.lt_add_right q hi) hj).eqTrans
    ((condVal_one (isLt_of_lt hi)).eqTrans (condVal_zero (isLt_of_le hpj)))

theorem blockDiagMat_bl (A B p q i j : PTm n)
    (hpi : Γ ⊢[PRAAx] le p i) (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ scalarZero :=
  (blockDiagMat_at A B p q i j hi (Order.lt_add_right q hj)).eqTrans
    ((condVal_zero (isLt_of_le hpi)).eqTrans (condVal_one (isLt_of_lt hj)))

theorem blockDiagMat_br (A B p q i j : PTm n)
    (hpi : Γ ⊢[PRAAx] le p i) (hi : Γ ⊢[PRAAx] lt i (p + q))
    (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ cell B (monus i p) (monus j p) :=
  (blockDiagMat_at A B p q i j hi hj).eqTrans
    ((condVal_zero (isLt_of_le hpi)).eqTrans (condVal_zero (isLt_of_le hpj)))

theorem blockDiagMat_br_shift (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) (p + i) (p + j) ≐ cell B i j :=
  (blockDiagMat_br A B p q (p + i) (p + j) (le_add_right p i) (Order.add_lt_add_left p hi)
    (le_add_right p j) (Order.add_lt_add_left p hj)).eqTrans
    (cell_congr (.eqRefl B) (add_monus' i p) (add_monus' j p))

theorem integralRect_blockDiagMat (pr A B p q : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime pr)
    (hA : Γ ⊢[PRAAx] integralRect pr A p p) (hB : Γ ⊢[PRAAx] integralRect pr B q q) :
    Γ ⊢[PRAAx] integralRect pr (blockDiagMat A B p q) (p + q) (p + q) := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hA, hB] using [subst_integralRect, subst_integral, subst_cell,
    subst_blockDiagMat, AnalyticNumberTheory.Fermat.subst_prime]
  ipra_scope [i, j] _ _ shifting [p]
  ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj, hp, hA, hB]
  · ipra_cases (lt_or_le j p') as [left, right] with [top, hj, hp, hA]
    · exact integral_congr (.eqRefl _) (blockDiagMat_tl _ _ _ _ _ _ top left).eqSymm
        (integralRect_at hA top left)
    · exact integral_congr (.eqRefl _) (blockDiagMat_tr _ _ _ _ _ _ top right hj).eqSymm
        (integral_zero _ hp)
  · ipra_cases (lt_or_le j p') as [left, right] with [bottom, hi, hj, hp, hB]
    · exact integral_congr (.eqRefl _) (blockDiagMat_bl _ _ _ _ _ _ bottom hi left).eqSymm
        (integral_zero _ hp)
    · exact integral_congr (.eqRefl _) (blockDiagMat_br _ _ _ _ _ _ bottom hi right hj).eqSymm
        (integralRect_at hB (Order.monus_lt_of_le_of_lt_add bottom hi)
          (Order.monus_lt_of_le_of_lt_add right hj))

theorem blockDiagMat_congr_matEq {A B C D p q : PTm n}
    (a : Γ ⊢[PRAAx] matEq A C p p) (b : Γ ⊢[PRAAx] matEq B D q q) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q) (blockDiagMat C D p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [a, b] using [subst_matEq, subst_blockDiagMat, subst_cell, subst_rationalEq]
  ipra_scope [i, j] _ _ shifting [p]
  ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj, a, b]
  · ipra_cases (lt_or_le j p') as [left, right] with [top, hj, a]
    · exact rationalEq_of_lookups (blockDiagMat_tl _ _ _ _ _ _ top left)
        (blockDiagMat_tl _ _ _ _ _ _ top left) (matEq_at a top left)
    · exact rationalEq_of_eq ((blockDiagMat_tr _ _ _ _ _ _ top right hj).eqTrans
        (blockDiagMat_tr _ _ _ _ _ _ top right hj).eqSymm)
  · ipra_cases (lt_or_le j p') as [left, right] with [bottom, hi, hj, b]
    · exact rationalEq_of_eq ((blockDiagMat_bl _ _ _ _ _ _ bottom hi left).eqTrans
        (blockDiagMat_bl _ _ _ _ _ _ bottom hi left).eqSymm)
    · exact rationalEq_of_lookups (blockDiagMat_br _ _ _ _ _ _ bottom hi right hj)
        (blockDiagMat_br _ _ _ _ _ _ bottom hi right hj)
        (matEq_at b (Order.monus_lt_of_le_of_lt_add bottom hi)
          (Order.monus_lt_of_le_of_lt_add right hj))

theorem blockDiagMat_mul (A B C D p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockDiagMat A B p q) (blockDiagMat C D p q) (p + q) (p + q) (p + q))
      (blockDiagMat (matMul A C p p p) (matMul B D q q q) p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matMul, subst_blockDiagMat]
  ipra_scope [i, j] _ _ shifting [p]
  ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj]
  · ipra_cases (lt_or_le j p') as [left, right] with [hi, hj, top]
    · refine rationalEq_trans ?_ (rationalEq_of_eq (blockDiagMat_tl _ _ _ _ _ _ top left).eqSymm)
      refine matMul_cell_prefix hi hj top left (le_add_right _ _) ?_ ?_
      · ipra_enter [hk, past] with [top] using
          [subst_cell, subst_multiply, subst_blockDiagMat, RationalGaussianEmbedding.subst_scalarZero]
        exact multiply_eq_zero_left (rationalEq_of_eq (blockDiagMat_tr _ _ _ _ _ _ top past hk))
      · ipra_enter [hk] with [top, left] using [subst_cell, subst_multiply, subst_blockDiagMat]
        exact multiply_congr (blockDiagMat_tl _ _ _ _ _ _ top hk) (blockDiagMat_tl _ _ _ _ _ _ hk left)
    · refine rationalEq_of_eq (Prf.eqTrans ?_ (blockDiagMat_tr _ _ _ _ _ _ top right hj).eqSymm)
      refine matMul_cell_zero hi hj ?_
      ipra_enter [hk] with [top, right, hj] using [subst_blockDiagMat]
      ipra_cases (lt_or_le (var 0) (Syn.shift p')) as [early, late] with [hk, top, right, hj]
      · exact multiply_eq_zero_right (rationalEq_of_eq (blockDiagMat_tr _ _ _ _ _ _ early right hj))
      · exact multiply_eq_zero_left (rationalEq_of_eq (blockDiagMat_tr _ _ _ _ _ _ top late hk))
  · ipra_cases (lt_or_le j p') as [left, right] with [hi, hj, bottom]
    · refine rationalEq_of_eq (Prf.eqTrans ?_ (blockDiagMat_bl _ _ _ _ _ _ bottom hi left).eqSymm)
      refine matMul_cell_zero hi hj ?_
      ipra_enter [hk] with [bottom, hi, left] using [subst_blockDiagMat]
      ipra_cases (lt_or_le (var 0) (Syn.shift p')) as [early, late] with [hk, bottom, hi, left]
      · exact multiply_eq_zero_left (rationalEq_of_eq (blockDiagMat_bl _ _ _ _ _ _ bottom hi early))
      · exact multiply_eq_zero_right (rationalEq_of_eq (blockDiagMat_bl _ _ _ _ _ _ late hk left))
    · refine rationalEq_trans ?_ (rationalEq_of_eq (blockDiagMat_br _ _ _ _ _ _ bottom hi right hj).eqSymm)
      refine matMul_cell_suffix hi hj (Order.monus_lt_of_le_of_lt_add bottom hi)
        (Order.monus_lt_of_le_of_lt_add right hj) ?_ ?_
      · ipra_enter [hk] with [bottom, hi] using
          [subst_cell, subst_multiply, subst_blockDiagMat, RationalGaussianEmbedding.subst_scalarZero]
        exact multiply_eq_zero_left (rationalEq_of_eq (blockDiagMat_bl _ _ _ _ _ _ bottom hi hk))
      · ipra_enter [hk] with [bottom, hi, right, hj] using
          [subst_cell, subst_multiply, subst_blockDiagMat, PTm.subst_monus]
        refine multiply_congr ?_ ?_
        · refine (blockDiagMat_br _ _ _ _ _ _ bottom hi (le_add_right _ _) (Order.add_lt_add_left _ hk)).eqTrans ?_
          exact cell_congr (.eqRefl _) (.eqRefl _) (add_monus' _ _)
        · refine (blockDiagMat_br _ _ _ _ _ _ (le_add_right _ _) (Order.add_lt_add_left _ hk) right hj).eqTrans ?_
          exact cell_congr (.eqRefl _) (add_monus' _ _) (.eqRefl _)

/-- Increasing the identity block by one adds the same border as `extendBlock1`. -/
theorem blockDiagMat_id_succ (B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (identityMat (succ p)) B (succ p) q)
      (extendBlock1 (blockDiagMat (identityMat p) B p q) (p + q))
      (succ (p + q)) (succ (p + q)) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_blockDiagMat, subst_identityMat,
    subst_extendBlock1]
  ipra_scope [_, _] _ _ shifting [p, q]
  refine rationalEq_of_eq (cell_eq_extendBlock1 hi hj ?_ ?_ ?_ ?_)
  · exact (blockDiagMat_tl _ _ _ _ _ _ (Order.lt_succ_of_le (zero_le p'))
      (Order.lt_succ_of_le (zero_le p'))).eqTrans (identityMat_diag _ _ _
        (Order.lt_succ_of_le (zero_le p')) (Order.lt_succ_of_le (zero_le p')) (.eqRefl zero))
  · intro Δ j hj
    have h0 : Δ ⊢[PRAAx] lt zero (succ p') := Order.lt_succ_of_le (zero_le p')
    ipra_cases (lt_or_le j p') as [left, right] with [h0, hj]
    · exact (blockDiagMat_tl _ _ _ _ _ _ h0 (Order.succ_le_succ left)).eqTrans
        (identityMat_off _ _ _ h0 (Order.succ_le_succ left) (.impI (succ_ne_zero Prf.hyp0.eqSymm)))
    · exact blockDiagMat_tr _ _ _ _ _ _ h0 (Order.succ_le_succ right)
        (lt_congr (.eqRefl _) (succ_add p' q').eqSymm (Order.succ_le_succ hj))
  · intro Δ i hi
    have h0 : Δ ⊢[PRAAx] lt zero (succ p') := Order.lt_succ_of_le (zero_le p')
    ipra_cases (lt_or_le i p') as [top, bottom] with [h0, hi]
    · exact (blockDiagMat_tl _ _ _ _ _ _ (Order.succ_le_succ top) h0).eqTrans
        (identityMat_off _ _ _ (Order.succ_le_succ top) h0 (.impI (succ_ne_zero Prf.hyp0)))
    · exact blockDiagMat_bl _ _ _ _ _ _ (Order.succ_le_succ bottom)
        (lt_congr (.eqRefl _) (succ_add p' q').eqSymm (Order.succ_le_succ hi)) h0
  · intro Δ i j hi hj
    have hi' : Δ ⊢[PRAAx] lt (succ i) (succ p' + q') :=
      lt_congr (.eqRefl _) (succ_add p' q').eqSymm (Order.succ_le_succ hi)
    have hj' : Δ ⊢[PRAAx] lt (succ j) (succ p' + q') :=
      lt_congr (.eqRefl _) (succ_add p' q').eqSymm (Order.succ_le_succ hj)
    ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj, hi', hj']
    · ipra_cases (lt_or_le j p') as [left, right] with [top, hj, hj']
      · exact (blockDiagMat_tl _ _ _ _ _ _ (Order.succ_le_succ top) (Order.succ_le_succ left)).eqTrans
          ((identityMat_succ_succ top left).eqTrans (blockDiagMat_tl _ _ _ _ _ _ top left).eqSymm)
      · exact (blockDiagMat_tr _ _ _ _ _ _ (Order.succ_le_succ top) (Order.succ_le_succ right) hj').eqTrans
          (blockDiagMat_tr _ _ _ _ _ _ top right hj).eqSymm
    · ipra_cases (lt_or_le j p') as [left, right] with [bottom, hi, hj, hi', hj']
      · exact (blockDiagMat_bl _ _ _ _ _ _ (Order.succ_le_succ bottom) hi' (Order.succ_le_succ left)).eqTrans
          (blockDiagMat_bl _ _ _ _ _ _ bottom hi left).eqSymm
      · refine (blockDiagMat_br _ _ _ _ _ _ (Order.succ_le_succ bottom) hi'
          (Order.succ_le_succ right) hj').eqTrans ?_
        exact (cell_congr (.eqRefl _) (succ_monus_succ i p') (succ_monus_succ j p')).eqTrans
          (blockDiagMat_br _ _ _ _ _ _ bottom hi right hj).eqSymm

theorem determinant_blockDiag_id_left (B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat (identityMat p) B p q) (p + q))
      (determinant B q) := by
  ipra_induct p using [subst_rationalEq, subst_determinant, subst_blockDiagMat, subst_identityMat]
  · refine rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) (zero_add q))) ?_
    refine determinant_congr_matEq _ _ _ ?_
    unfold matEq matEqRow
    ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_blockDiagMat, subst_identityMat]
    refine rationalEq_of_eq ((blockDiagMat_br _ _ _ _ _ _ (zero_le _)
      (lt_congr (.eqRefl _) (zero_add _).eqSymm hi) (zero_le _)
      (lt_congr (.eqRefl _) (zero_add _).eqSymm hj)).eqTrans ?_)
    exact cell_congr (.eqRefl _) (monus_zero _) (monus_zero _)
  · ipra_step [ih] using [subst_rationalEq, subst_determinant, subst_blockDiagMat, subst_identityMat]
    ipra_scope k _ _ shifting [B, q]
    refine rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) (succ_add k q'))) ?_
    refine rationalEq_trans (determinant_congr_matEq _ _ _ (blockDiagMat_id_succ B' k q')) ?_
    exact rationalEq_trans (determinant_extendBlock1 _ _) ih

/-! ### Shift Permutation Matrix (`shiftPermMat p q`) -/

def shiftPermIdx (p q r : PTm n) : PTm n := condVal (isLt r q) (p + r) (monus r q)

ipra_subst shiftPermIdx [subst_condVal, subst_isLt, PTm.subst_add, PTm.subst_monus]

theorem shiftPermIdx_congr {p p' q q' r r' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] shiftPermIdx p q r ≐ shiftPermIdx p' q' r' :=
  condVal_congr (isLt_congr hr hq) (congrAdd hp hr) (congrMonus hr hq)

theorem shiftPermIdx_lt (p q r : PTm n) (h : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] shiftPermIdx p q r ≐ p + r :=
  condVal_one (isLt_of_lt h)

theorem shiftPermIdx_ge (p q r : PTm n) (h : Γ ⊢[PRAAx] le q r) :
    Γ ⊢[PRAAx] shiftPermIdx p q r ≐ monus r q :=
  condVal_zero (isLt_of_le h)

theorem shiftPermIdx_lt_bound (p q r : PTm n) (hr : Γ ⊢[PRAAx] lt r (p + q)) :
    Γ ⊢[PRAAx] lt (shiftPermIdx p q r) (p + q) := by
  refine .orE (lt_or_le r q) ?_ ?_
  · exact lt_congr (shiftPermIdx_lt p q r Prf.hyp0).eqSymm (.eqRefl (p + q))
      (Order.add_lt_add_left p Prf.hyp0)
  · have hm := Order.monus_lt_of_le_of_lt_add Prf.hyp0 (lt_congr (.eqRefl r) (add_comm p q) hr.wk)
    exact lt_congr (shiftPermIdx_ge p q r Prf.hyp0).eqSymm (.eqRefl (p + q))
      (Order.lt_add_right q hm)

theorem shiftPermIdx_invol (p q r : PTm n) (hr : Γ ⊢[PRAAx] lt r (p + q)) :
    Γ ⊢[PRAAx] shiftPermIdx q p (shiftPermIdx p q r) ≐ r := by
  refine .orE (lt_or_le r q) ?_ ?_
  · have hs : (lt r q :: Γ) ⊢[PRAAx] shiftPermIdx p q r ≐ p + r := shiftPermIdx_lt p q r Prf.hyp0
    have hl : (lt r q :: Γ) ⊢[PRAAx] le p (shiftPermIdx p q r) :=
      le_congr (.eqRefl p) hs.eqSymm (le_add_right p r)
    exact (shiftPermIdx_ge q p (shiftPermIdx p q r) hl).eqTrans
      ((congrMonus hs (.eqRefl p)).eqTrans (add_monus' r p))
  · have hs : (le q r :: Γ) ⊢[PRAAx] shiftPermIdx p q r ≐ monus r q := shiftPermIdx_ge p q r Prf.hyp0
    have hm := Order.monus_lt_of_le_of_lt_add Prf.hyp0 (lt_congr (.eqRefl r) (add_comm p q) hr.wk)
    have hlt : (le q r :: Γ) ⊢[PRAAx] lt (shiftPermIdx p q r) p :=
      lt_congr hs.eqSymm (.eqRefl p) hm
    exact (shiftPermIdx_lt q p (shiftPermIdx p q r) hlt).eqTrans
      ((congrAdd (.eqRefl q) hs).eqTrans (eq_add_of_le Prf.hyp0).eqSymm)

private def shiftPermBody : PTm 3 :=
  condVal (isEq (shiftPermIdx (fstT (var 2)) (sndT (var 2)) (var 0)) (var 1)) scalarOne scalarZero

def shiftPermMat (p q : PTm n) : PTm n := table shiftPermBody (p + q) (p + q) (pairT p q)

private def shiftPermInvBody : PTm 3 :=
  condVal (isEq (var 0) (shiftPermIdx (fstT (var 2)) (sndT (var 2)) (var 1))) scalarOne scalarZero

def shiftPermInvMat (p q : PTm n) : PTm n := table shiftPermInvBody (p + q) (p + q) (pairT p q)

ipra_subst shiftPermMat [subst_table, subst_pairT, PTm.subst_add]
ipra_subst shiftPermInvMat [subst_table, subst_pairT, PTm.subst_add]

theorem shiftPermMat_at (p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (shiftPermMat p q) i j ≐
      condVal (isEq (shiftPermIdx p q i) j) scalarOne scalarZero := by
  refine (table_lookup shiftPermBody (p + q) (p + q) (pairT p q) i j hi hj).eqTrans ?_
  simp only [shiftPermBody, inst3, subst_condVal, subst_isEq, subst_shiftPermIdx, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (isEq_congr (shiftPermIdx_congr (fst_pair p q) (snd_pair p q) (.eqRefl i)) (.eqRefl j))
    (.eqRefl _) (.eqRefl _)

theorem shiftPermInvMat_at (p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (shiftPermInvMat p q) i j ≐
      condVal (isEq i (shiftPermIdx p q j)) scalarOne scalarZero := by
  refine (table_lookup shiftPermInvBody (p + q) (p + q) (pairT p q) i j hi hj).eqTrans ?_
  simp only [shiftPermInvBody, inst3, subst_condVal, subst_isEq, subst_shiftPermIdx, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (isEq_congr (.eqRefl i) (shiftPermIdx_congr (fst_pair p q) (snd_pair p q) (.eqRefl j)))
    (.eqRefl _) (.eqRefl _)

theorem matMul_shiftPerm_left (A p q N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (shiftPermMat p q) A (p + q) (p + q) N) i j)
      (cell A (shiftPermIdx p q i) j) := by
  have hc := shiftPermIdx_lt_bound p q i hi
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell_single hi hj hc ?_).eqTrans
    (multiply_congr ((shiftPermMat_at _ _ _ _ hi hc).eqTrans (condVal_one (isEq_self _))) (.eqRefl _))))
    (rationalEq_multiply_one_left _)
  ipra_enter [hk, hne] with [hi] using [subst_shiftPermIdx, subst_shiftPermMat]
  exact multiply_eq_zero_left (rationalEq_of_eq ((shiftPermMat_at _ _ _ _ hi hk).eqTrans
    (condVal_zero (isEq_of_ne (Order.ne_symm hne)))))

theorem matMul_shiftPermInv_right (A M p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (shiftPermInvMat p q) M (p + q) (p + q)) i j)
      (cell A i (shiftPermIdx p q j)) := by
  have hc := shiftPermIdx_lt_bound p q j hj
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell_single hi hj hc ?_).eqTrans
    (multiply_congr (.eqRefl _) ((shiftPermInvMat_at _ _ _ _ hc hj).eqTrans (condVal_one (isEq_self _))))))
    (rationalEq_multiply_one_right _)
  ipra_enter [hk, hne] with [hj] using [subst_shiftPermIdx, subst_shiftPermInvMat]
  exact multiply_eq_zero_right (rationalEq_of_eq ((shiftPermInvMat_at _ _ _ _ hk hj).eqTrans
    (condVal_zero (isEq_of_ne hne))))

theorem shiftPerm_inv (p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (shiftPermMat p q) (shiftPermInvMat p q) (p + q) (p + q) (p + q))
      (identityMat (p + q)) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_rationalEq, subst_cell, subst_matMul, subst_shiftPermMat,
    subst_shiftPermInvMat, subst_identityMat]
  ipra_scope [i, j] _ Δ shifting [p, q]
  refine rationalEq_trans (matMul_shiftPerm_left _ _ _ _ _ _ hi hj) (rationalEq_of_eq ?_)
  have hInv := shiftPermInvMat_at p' q' _ j (shiftPermIdx_lt_bound p' q' i hi) hj
  have hId := identityMat_at _ _ _ hi hj
  ipra_cases (eq_or_ne (shiftPermIdx p' q' i) (shiftPermIdx p' q' j)) as [h, hne]
    with [hi, hj, hInv, hId]
  · have hij := (shiftPermIdx_invol p' q' i hi).eqSymm.eqTrans
      ((shiftPermIdx_congr (.eqRefl q') (.eqRefl p') h).eqTrans (shiftPermIdx_invol p' q' j hj))
    exact (hInv.eqTrans (condVal_one (isEq_of_eq h))).eqTrans
      (hId.eqTrans (condVal_one (isEq_of_eq hij))).eqSymm
  · exact (hInv.eqTrans (condVal_zero (isEq_of_ne hne))).eqTrans
      (hId.eqTrans (condVal_zero (isEq_of_ne
        (.impI (hne.wk.impE (shiftPermIdx_congr (.eqRefl p') (.eqRefl q') Prf.hyp0)))))).eqSymm

/-- Simultaneously shifting the row and column indices swaps the two diagonal blocks. -/
theorem blockDiagMat_shift_at (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) (shiftPermIdx p q i) (shiftPermIdx p q j) ≐
      cell (blockDiagMat B A q p) i j := by
  have hi' := lt_congr (.eqRefl _) (add_comm p q) hi
  have hj' := lt_congr (.eqRefl _) (add_comm p q) hj
  ipra_cases (lt_or_le i q) as [top, bottom] with [hi', hj']
  · have hsi := shiftPermIdx_lt p q i top
    ipra_cases (lt_or_le j q) as [left, right] with [top, hsi, hj']
    · refine (cell_congr (.eqRefl _) hsi (shiftPermIdx_lt p q j left)).eqTrans ?_
      exact (blockDiagMat_br_shift _ _ _ _ _ _ top left).eqTrans
        (blockDiagMat_tl _ _ _ _ _ _ top left).eqSymm
    · refine (cell_congr (.eqRefl _) hsi (shiftPermIdx_ge p q j right)).eqTrans ?_
      exact (blockDiagMat_bl _ _ _ _ _ _ (le_add_right p i) (Order.add_lt_add_left p top)
        (Order.monus_lt_of_le_of_lt_add right hj')).eqTrans
        (blockDiagMat_tr _ _ _ _ _ _ top right hj').eqSymm
  · have hsi := shiftPermIdx_ge p q i bottom
    have hip := Order.monus_lt_of_le_of_lt_add bottom hi'
    ipra_cases (lt_or_le j q) as [left, right] with [bottom, hsi, hip, hi', hj']
    · refine (cell_congr (.eqRefl _) hsi (shiftPermIdx_lt p q j left)).eqTrans ?_
      exact (blockDiagMat_tr _ _ _ _ _ _ hip (le_add_right p j) (Order.add_lt_add_left p left)).eqTrans
        (blockDiagMat_bl _ _ _ _ _ _ bottom hi' left).eqSymm
    · refine (cell_congr (.eqRefl _) hsi (shiftPermIdx_ge p q j right)).eqTrans ?_
      exact (blockDiagMat_tl _ _ _ _ _ _ hip (Order.monus_lt_of_le_of_lt_add right hj')).eqTrans
        (blockDiagMat_br _ _ _ _ _ _ bottom hi' right hj').eqSymm

theorem determinant_blockDiag_id_right (A p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat A (identityMat q) p q) (p + q))
      (determinant A p) := by
  let M := blockDiagMat A (identityMat q) p q
  let P := shiftPermMat p q
  let Q := shiftPermInvMat p q
  have hConj : Γ ⊢[PRAAx] matEq
      (matMul (matMul P M (p + q) (p + q) (p + q)) Q (p + q) (p + q) (p + q))
      (blockDiagMat (identityMat q) A q p) (p + q) (p + q) := by
    unfold matEq matEqRow
    ipra_enter [hi, hj] using [M, P, Q, subst_cell, subst_rationalEq, subst_matMul, subst_shiftPermMat,
      subst_shiftPermInvMat, subst_blockDiagMat, subst_identityMat]
    refine rationalEq_trans (matMul_shiftPermInv_right _ _ _ _ _ _ hi hj) ?_
    refine rationalEq_trans (matMul_shiftPerm_left _ _ _ _ _ _ hi (shiftPermIdx_lt_bound _ _ _ hj)) ?_
    exact rationalEq_of_eq (blockDiagMat_shift_at _ _ _ _ _ _ hi hj)
  have h1 := determinant_conj_inv (Γ := Γ) P Q M (p + q) (shiftPerm_inv (Γ := Γ) p q)
  have h2 := determinant_congr_matEq _ (blockDiagMat (identityMat q) A q p) (p + q) hConj
  have h3 := rationalEq_of_eq (determinant_congr (Γ := Γ) (.eqRefl (blockDiagMat (identityMat q) A q p))
    (add_comm p q))
  have h4 := determinant_blockDiag_id_left (Γ := Γ) A q p
  exact rationalEq_trans (rationalEq_symm h1) (rationalEq_trans h2 (rationalEq_trans h3 h4))

theorem determinant_blockDiag (A B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat A B p q) (p + q))
      (RationalArithmetic.multiply (determinant A p) (determinant B q)) := by
  let L := blockDiagMat A (identityMat q) p q
  let R := blockDiagMat (identityMat p) B p q
  have hLR : Γ ⊢[PRAAx] matEq (matMul L R (p + q) (p + q) (p + q)) (blockDiagMat A B p q) (p + q) (p + q) :=
    matEq_trans (blockDiagMat_mul A (identityMat q) (identityMat p) B p q)
      (blockDiagMat_congr_matEq (matMul_id_right A p p) (matMul_id_left B q q))
  have hDet1 := rationalEq_trans (determinant_congr_matEq _ _ (p + q) (matEq_symm hLR))
    (determinant_matMul L R (p + q))
  have hDetL := determinant_blockDiag_id_right (Γ := Γ) A p q
  have hDetR := determinant_blockDiag_id_left (Γ := Γ) B p q
  exact rationalEq_trans hDet1 (rationalEq_of_eq
    (RationalDivision.multiply_rationalEq_congr hDetL hDetR))

#print axioms tailMat_at
#print axioms extendBlock1_identity
#print axioms matMul_extendDiag1
#print axioms matMul_extendBlock1_left
#print axioms matMul_extendBlock1_right
#print axioms extendBlock1_mul
#print axioms unimodular_extendBlock1
#print axioms determinant_extendDiag1
#print axioms determinant_extendBlock1
#print axioms integralRect_hcatMat
#print axioms integralRect_vcatMat
#print axioms integralRect_blockDiagMat
#print axioms blockDiagMat_mul
#print axioms determinant_blockDiag_id_left
#print axioms shiftPerm_inv
#print axioms determinant_blockDiag_id_right
#print axioms determinant_blockDiag

end LeanProofs.IPRA.Analysis.RationalBlockMatrices
