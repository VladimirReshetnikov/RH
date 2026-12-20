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
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero subst_qzero qadd subst_qadd qmul subst_qmul)
open GaussianRationalSyntheticDivision
  (qone qmul_congr qmul_zero_left qmul_zero_right qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open GaussianRationalSyntheticDivision (qzero_add)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarData subst_scalarData scalarBody scalar_body_at zeroTerms sum_zero_of_terms)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed embed_eq_iff embed_congr embed_equal embed_zero
    embed_one embed_add embed_multiply embed_canonical)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_embedding)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision
  (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq rationalEq_recode)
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

theorem matMul_extendBlock1_left (U d B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendBlock1 U M) (extendDiag1 d B M N) (succ M) (succ M) (succ N))
      (extendDiag1 d (matMul U B M M N) M N) (succ M) (succ N) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matMul, subst_extendBlock1, subst_extendDiag1]
  ipra_scope [i, j] _ Δ shifting [U₂ := U, d₂ := d, B₂ := B, M₂ := M, N₂ := N]
  let X := extendBlock1 U₂ M₂
  let Y := extendDiag1 d₂ B₂ M₂ N₂
  ipra_cases (zero_or_succ i) as [hi0, hiS]
  · ipra_scope _ _ Δ₁
    have hm0 : Δ₁ ⊢[PRAAx] lt zero (succ M₂) := Order.lt_succ_of_le (zero_le M₂)
    have hit : Δ₁ ⊢[PRAAx] inst2 scalarBody zero (scalarData (matrix X (succ M₂) (succ M₂))
        (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) ≐
        embed (cell (extendDiag1 d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂) (var 1) (var 0)) := by
      have hbody := scalar_body_at (Γ := Δ₁) (matrix X (succ M₂) (succ M₂))
        (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0) zero
      have hX := (matrix_lookup X (succ M₂) (succ M₂) (var 1) zero hi.wk hm0).eqTrans
        ((embed_congr ((cell_congr (.eqRefl X) Prf.hyp0 (.eqRefl zero)).eqTrans
          (extendDiag1_zero_zero scalarOne U₂ M₂ M₂))).eqTrans embed_one)
      have hY := matrix_lookup Y (succ M₂) (succ N₂) zero (var 0) hm0 hj.wk
      have hTarget : Δ₁ ⊢[PRAAx] embed (cell Y zero (var 0)) ≐
          embed (cell (extendDiag1 d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂) (var 1) (var 0)) := by
        refine .orE (zero_or_succ (var 0)) ?_ ?_
        · exact embed_congr (((cell_congr (.eqRefl Y) (.eqRefl zero) Prf.hyp0).eqTrans
            (extendDiag1_zero_zero d₂ B₂ M₂ N₂)).eqTrans
            ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_zero d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂)).eqSymm)
        · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: Δ₁) ⊢[PRAAx] lt (pred (var 0)) N₂ :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ N₂)) hj.wk.wk)
          exact embed_congr (((cell_congr (.eqRefl Y) (.eqRefl zero) Prf.hyp0).eqTrans
            (extendDiag1_zero_succ d₂ B₂ M₂ N₂ (pred (var 0)) hjpos)).eqTrans
            ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_succ d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂ (pred (var 0)) hjpos)).eqSymm)
      exact hbody.eqTrans ((qmul_congr hX hY).eqTrans
        ((one_mul_canonical _ (embed_canonical _)).eqTrans hTarget))
    have hzero : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ M₂)) ⟶ neg (var 0 ≐ Syn.shift zero) ⟶
        inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix X (succ M₂) (succ M₂))
          (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0))) ≐ qzero) := by
      ipra_enter [hk, hne] with [hi0] using [Δ, Δ₁, i, Fin.succ_one_eq_two]
      ipra_scope k _ Δ' shifting [M' := M₂, U' := U₂]
      let i' : PTm (n + 3) := var 2
      have hX0 : Δ' ⊢[PRAAx] cell (matrix (extendBlock1 U' M') (succ M') (succ M')) i' k ≐ qzero := by
        refine .orE (zero_or_succ k) ?_ ?_
        · exact .botE _ (.impE Prf.hyp0.wk Prf.hyp0)
        · have hkpos : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt (pred k) M' :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ M')) Prf.hyp1.wk)
          have hMi : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt zero (succ M') :=
            Order.lt_succ_of_le (zero_le M')
          have hMk : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt (pred k).succ (succ M') :=
            Order.succ_le_succ hkpos
          exact (matrix_lookup (extendBlock1 U' M') (succ M') (succ M') i' k
            (lt_congr hi0.wk.eqSymm (.eqRefl (succ M')) hMi)
            (lt_congr Prf.hyp0.eqSymm (.eqRefl (succ M')) hMk)).eqTrans
            ((embed_congr ((cell_congr (.eqRefl _) hi0.wk Prf.hyp0).eqTrans
              (extendDiag1_zero_succ scalarOne U' M' M' (pred k) hkpos))).eqTrans embed_zero)
      have hbody := scalar_body_at (Γ := Δ') (matrix (extendBlock1 U' M') (succ M') (succ M'))
        (matrix (extendDiag1 (Syn.shift d₂) (Syn.shift B₂) M' (Syn.shift N₂)) (succ M') (succ (Syn.shift N₂)))
        i' (var 1) k
      simpa only [Δ', X, Y, M', U', i', k, Syn.shift, PTm.subst_succ, subst_scalarData, subst_matrix,
        subst_extendBlock1, subst_extendDiag1] using
        hbody.eqTrans ((qmul_congr hX0 (.eqRefl _)).eqTrans (qmul_zero_left _))
    have hsum := qsum_single_term scalarBody (succ M₂) zero
      (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0))
      (embed (cell (extendDiag1 d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂) (var 1) (var 0)))
      hm0 (embed_canonical _) hit hzero
    exact (embed_eq_iff _ _).iffMp
      ((matMul_cell_embedding X Y (succ M₂) (succ M₂) (succ N₂) (var 1) (var 0) hi.wk hj.wk).eqTrans hsum)
  · ipra_scope _ _ Δ₁
    have hipos : Δ₁ ⊢[PRAAx] lt (pred i) M₂ :=
      Order.le_of_lt_succ (lt_congr hiS (.eqRefl _) hi.wk)
    ipra_cases (zero_or_succ j) as [hj0, hjS] with [hiS, hiTail := hipos]
    · ipra_scope _ _ Δ₂
      have hzT : Δ₂ ⊢[PRAAx] zeroTerms scalarBody (succ M₂)
          (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) := by
        ipra_enter [hk] with [hi' := hiS, hj0, hipos' := hiTail]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, PTm.subst_pred, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [M' := M₂, N' := N₂, U' := U₂, d' := d₂, B' := B₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hbody := scalar_body_at (Γ := Δ') (matrix (extendBlock1 U' M') (succ M') (succ M'))
          (matrix (extendDiag1 d' B' M' N') (succ M') (succ N')) i' j' k
        refine .orE (zero_or_succ k) ?_ ?_
        · have hX : ((k ≐ zero) :: Δ') ⊢[PRAAx]
              cell (matrix (extendBlock1 U' M') (succ M') (succ M')) i' k ≐ qzero :=
            (matrix_lookup _ _ _ _ _ (lt_congr hi'.wk.eqSymm (.eqRefl _) (Order.succ_le_succ hipos'.wk))
              (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le M')))).eqTrans
              ((embed_congr ((cell_congr (.eqRefl _) hi'.wk Prf.hyp0).eqTrans
                (extendDiag1_succ_zero scalarOne U' M' M' (pred i') hipos'.wk))).eqTrans embed_zero)
          simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
            subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1] using
            hbody.wk.eqTrans ((qmul_congr hX (.eqRefl _)).eqTrans (qmul_zero_left _))
        · have hkpos : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt (pred k) M' :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ M')) Prf.hyp0.wk)
          have hY : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx]
              cell (matrix (extendDiag1 d' B' M' N') (succ M') (succ N')) k j' ≐ qzero :=
            (matrix_lookup _ _ _ _ _ (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (Order.succ_le_succ hkpos))
              (lt_congr hj0.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le N')))).eqTrans
              ((embed_congr ((cell_congr (.eqRefl _) Prf.hyp0 hj0.wk).eqTrans
                (extendDiag1_succ_zero d' B' M' N' (pred k) hkpos))).eqTrans embed_zero)
          simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
            subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1] using
            hbody.wk.eqTrans ((qmul_congr (.eqRefl _) hY).eqTrans (qmul_zero_right _))
      have hzero := sum_zero_of_terms scalarBody (succ M₂)
        (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) hzT
      have hR : Δ₂ ⊢[PRAAx]
          cell (extendDiag1 d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐ scalarZero :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_succ_zero d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂ (pred (var 1)) hipos.wk)
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding X Y (succ M₂) (succ M₂) (succ N₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hzero.eqTrans ((embed_congr hR).eqTrans embed_zero).eqSymm))
    · ipra_scope _ _ Δ₂
      have hjpos : Δ₂ ⊢[PRAAx] lt (pred j) N₂ :=
        Order.le_of_lt_succ (lt_congr hjS (.eqRefl _) hj.wk.wk)
      have hshift := GaussianRationalFiniteSum.sum_shift_first (Γ := Δ₂) scalarBody M₂
        (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0))
      have hz0 : Δ₂ ⊢[PRAAx] inst2 scalarBody zero
          (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) ≐ qzero := by
        have hbody := scalar_body_at (Γ := Δ₂) (matrix X (succ M₂) (succ M₂))
          (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0) zero
        have hX : Δ₂ ⊢[PRAAx] cell (matrix X (succ M₂) (succ M₂)) (var 1) zero ≐ qzero :=
          (matrix_lookup X (succ M₂) (succ M₂) (var 1) zero hi.wk.wk
            (Order.lt_succ_of_le (zero_le M₂))).eqTrans
            ((embed_congr ((cell_congr (.eqRefl X) Prf.hyp1 (.eqRefl zero)).eqTrans
              (extendDiag1_succ_zero scalarOne U₂ M₂ M₂ (pred (var 1)) hipos.wk))).eqTrans embed_zero)
        exact hbody.eqTrans ((qmul_congr hX (.eqRefl _)).eqTrans (qmul_zero_left _))
      have htail : Δ₂ ⊢[PRAAx]
          sum (shiftBody scalarBody) M₂
            (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) ≐
          scalarDot (matrix U₂ M₂ M₂) (matrix B₂ M₂ N₂) M₂ (pred (var 1)) (pred (var 0)) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded (shiftBody scalarBody) scalarBody M₂ _ _ ?_
        ipra_enter [hk] with [hi' := hiS, hj' := hjS, hipos' := hiTail, hjpos' := hjpos]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, PTm.subst_pred, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [M' := M₂, N' := N₂, U' := U₂, d' := d₂, B' := B₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hX := (matrix_lookup (extendBlock1 U' M') (succ M') (succ M') i' (succ k)
          (lt_congr hi'.eqSymm (.eqRefl _) (Order.succ_le_succ hipos')) (Order.succ_le_succ Prf.hyp0)).eqTrans
          ((embed_congr ((cell_congr (.eqRefl _) hi' (.eqRefl (succ k))).eqTrans
            (extendDiag1_succ_succ scalarOne U' M' M' (pred i') k hipos' Prf.hyp0))).eqTrans
            (matrix_lookup U' M' M' (pred i') k hipos' Prf.hyp0).eqSymm)
        have hY := (matrix_lookup (extendDiag1 d' B' M' N') (succ M') (succ N') (succ k) j'
          (Order.succ_le_succ Prf.hyp0) (lt_congr hj'.eqSymm (.eqRefl _) (Order.succ_le_succ hjpos'))).eqTrans
          ((embed_congr ((cell_congr (.eqRefl _) (.eqRefl (succ k)) hj').eqTrans
            (extendDiag1_succ_succ d' B' M' N' k (pred j') Prf.hyp0 hjpos'))).eqTrans
            (matrix_lookup B' M' N' k (pred j') Prf.hyp0 hjpos').eqSymm)
        have hbodyL := scalar_body_at (Γ := Δ') (matrix (extendBlock1 U' M') (succ M') (succ M'))
          (matrix (extendDiag1 d' B' M' N') (succ M') (succ N')) i' j' (succ k)
        have hbodyR := scalar_body_at (Γ := Δ') (matrix U' M' M') (matrix B' M' N')
          (pred i') (pred j') k
        have hAll : Δ' ⊢[PRAAx] inst2 (shiftBody scalarBody) k
            (scalarData (matrix (extendBlock1 U' M') (succ M') (succ M'))
              (matrix (extendDiag1 d' B' M' N') (succ M') (succ N')) i' j') ≐
            inst2 scalarBody k (scalarData (matrix U' M' M') (matrix B' M' N') (pred i') (pred j')) := by
          rw [inst2_shiftBody]
          exact hbodyL.eqTrans ((qmul_congr hX hY).eqTrans hbodyR.eqSymm)
        simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
          subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1, PTm.subst_pred,
          RationalGaussianEmbedding.subst_scalarOne] using hAll
      have hdot : Δ₂ ⊢[PRAAx]
          scalarDot (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (succ M₂) (var 1) (var 0) ≐
          embed (cell (matMul U₂ B₂ M₂ M₂ N₂) (pred (var 1)) (pred (var 0))) :=
        hshift.eqTrans ((qadd_congr hz0 htail).eqTrans
          ((qzero_add _ (qsum_canonical scalarBody M₂ _)).eqTrans
            (matMul_cell_embedding U₂ B₂ M₂ M₂ N₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos).eqSymm))
      have hR := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_succ_succ d₂ (matMul U₂ B₂ M₂ M₂ N₂) M₂ N₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos)
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding X Y (succ M₂) (succ M₂) (succ N₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hdot.eqTrans (embed_congr hR.eqSymm)))

theorem matMul_extendBlock1_right (d B U M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendDiag1 d B M N) (extendBlock1 U N) (succ M) (succ N) (succ N))
      (extendDiag1 d (matMul B U M N N) M N) (succ M) (succ N) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matMul, subst_extendBlock1, subst_extendDiag1]
  ipra_scope [i, j] _ Δ shifting [U₂ := U, d₂ := d, B₂ := B, M₂ := M, N₂ := N]
  let Y := extendDiag1 d₂ B₂ M₂ N₂
  let X := extendBlock1 U₂ N₂
  ipra_cases (zero_or_succ j) as [hj0, hjS]
  · ipra_scope _ _ Δ₁
    have hn0 : Δ₁ ⊢[PRAAx] lt zero (succ N₂) := Order.lt_succ_of_le (zero_le N₂)
    have hit : Δ₁ ⊢[PRAAx] inst2 scalarBody zero (scalarData (matrix Y (succ M₂) (succ N₂))
        (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) ≐
        embed (cell (extendDiag1 d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂) (var 1) (var 0)) := by
      have hbody := scalar_body_at (Γ := Δ₁) (matrix Y (succ M₂) (succ N₂))
        (matrix X (succ N₂) (succ N₂)) (var 1) (var 0) zero
      have hY := matrix_lookup Y (succ M₂) (succ N₂) (var 1) zero hi.wk hn0
      have hX := (matrix_lookup X (succ N₂) (succ N₂) zero (var 0) hn0 hj.wk).eqTrans
        ((embed_congr ((cell_congr (.eqRefl X) (.eqRefl zero) Prf.hyp0).eqTrans
          (extendDiag1_zero_zero scalarOne U₂ N₂ N₂))).eqTrans embed_one)
      have hTarget : Δ₁ ⊢[PRAAx] embed (cell Y (var 1) zero) ≐
          embed (cell (extendDiag1 d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂) (var 1) (var 0)) := by
        refine .orE (zero_or_succ (var 1)) ?_ ?_
        · exact embed_congr (((cell_congr (.eqRefl Y) Prf.hyp0 (.eqRefl zero)).eqTrans
            (extendDiag1_zero_zero d₂ B₂ M₂ N₂)).eqTrans
            ((cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp1).eqTrans
              (extendDiag1_zero_zero d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂)).eqSymm)
        · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ₁) ⊢[PRAAx] lt (pred (var 1)) M₂ :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ M₂)) hi.wk.wk)
          exact embed_congr (((cell_congr (.eqRefl Y) Prf.hyp0 (.eqRefl zero)).eqTrans
            (extendDiag1_succ_zero d₂ B₂ M₂ N₂ (pred (var 1)) hipos)).eqTrans
            ((cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp1).eqTrans
              (extendDiag1_succ_zero d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂ (pred (var 1)) hipos)).eqSymm)
      exact hbody.eqTrans ((qmul_congr hY hX).eqTrans
        ((qmul_one_right _ (embed_canonical _)).eqTrans hTarget))
    have hzero : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ N₂)) ⟶ neg (var 0 ≐ Syn.shift zero) ⟶
        inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix Y (succ M₂) (succ N₂))
          (matrix X (succ N₂) (succ N₂)) (var 1) (var 0))) ≐ qzero) := by
      ipra_enter [hk, hne] with [hj0] using [Δ, Δ₁, j, Fin.succ_zero_eq_one]
      ipra_scope k _ Δ' shifting [N' := N₂, U' := U₂]
      let j' : PTm (n + 3) := var 1
      have hX0 : Δ' ⊢[PRAAx] cell (matrix (extendBlock1 U' N') (succ N') (succ N')) k j' ≐ qzero := by
        refine .orE (zero_or_succ k) ?_ ?_
        · exact .botE _ (.impE Prf.hyp0.wk Prf.hyp0)
        · have hkpos : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt (pred k) N' :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ N')) Prf.hyp1.wk)
          exact (matrix_lookup (extendBlock1 U' N') (succ N') (succ N') k j'
            (lt_congr Prf.hyp0.eqSymm (.eqRefl (succ N')) (Order.succ_le_succ hkpos))
            (lt_congr hj0.wk.eqSymm (.eqRefl (succ N')) (Order.lt_succ_of_le (zero_le N')))).eqTrans
            ((embed_congr ((cell_congr (.eqRefl _) Prf.hyp0 hj0.wk).eqTrans
              (extendDiag1_succ_zero scalarOne U' N' N' (pred k) hkpos))).eqTrans embed_zero)
      have hbody := scalar_body_at (Γ := Δ')
        (matrix (extendDiag1 (Syn.shift d₂) (Syn.shift B₂) (Syn.shift M₂) N') (succ (Syn.shift M₂)) (succ N'))
        (matrix (extendBlock1 U' N') (succ N') (succ N')) (var 2) j' k
      simpa only [Δ', X, Y, N', U', j', k, Syn.shift, PTm.subst_succ, subst_scalarData, subst_matrix,
        subst_extendBlock1, subst_extendDiag1] using
        hbody.eqTrans ((qmul_congr (.eqRefl _) hX0).eqTrans (qmul_zero_right _))
    have hsum := qsum_single_term scalarBody (succ N₂) zero
      (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0))
      (embed (cell (extendDiag1 d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂) (var 1) (var 0)))
      hn0 (embed_canonical _) hit hzero
    exact (embed_eq_iff _ _).iffMp
      ((matMul_cell_embedding Y X (succ M₂) (succ N₂) (succ N₂) (var 1) (var 0) hi.wk hj.wk).eqTrans hsum)
  · ipra_scope _ _ Δ₁
    have hjpos : Δ₁ ⊢[PRAAx] lt (pred j) N₂ :=
      Order.le_of_lt_succ (lt_congr hjS (.eqRefl _) hj.wk)
    ipra_cases (zero_or_succ i) as [hi0, hiS] with [hjS, hjTail := hjpos]
    · ipra_scope _ _ Δ₂
      have hzT : Δ₂ ⊢[PRAAx] zeroTerms scalarBody (succ N₂)
          (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) := by
        ipra_enter [hk] with [hi0, hj' := hjS, hjpos' := hjTail]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, PTm.subst_pred, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [M' := M₂, N' := N₂, U' := U₂, d' := d₂, B' := B₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hbody := scalar_body_at (Γ := Δ') (matrix (extendDiag1 d' B' M' N') (succ M') (succ N'))
          (matrix (extendBlock1 U' N') (succ N') (succ N')) i' j' k
        refine .orE (zero_or_succ k) ?_ ?_
        · have hX : ((k ≐ zero) :: Δ') ⊢[PRAAx]
              cell (matrix (extendBlock1 U' N') (succ N') (succ N')) k j' ≐ qzero :=
            (matrix_lookup _ _ _ _ _
              (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le N')))
              (lt_congr hj'.wk.eqSymm (.eqRefl _) (Order.succ_le_succ hjpos'.wk))).eqTrans
              ((embed_congr ((cell_congr (.eqRefl _) Prf.hyp0 hj'.wk).eqTrans
                (extendDiag1_zero_succ scalarOne U' N' N' (pred j') hjpos'.wk))).eqTrans embed_zero)
          simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
            subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1] using
            hbody.wk.eqTrans ((qmul_congr (.eqRefl _) hX).eqTrans (qmul_zero_right _))
        · have hkpos : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx] lt (pred k) N' :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ N')) Prf.hyp0.wk)
          have hY : ((k ≐ (pred k).succ) :: Δ') ⊢[PRAAx]
              cell (matrix (extendDiag1 d' B' M' N') (succ M') (succ N')) i' k ≐ qzero :=
            (matrix_lookup _ _ _ _ _
              (lt_congr hi0.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le M')))
              (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (Order.succ_le_succ hkpos))).eqTrans
              ((embed_congr ((cell_congr (.eqRefl _) hi0.wk Prf.hyp0).eqTrans
                (extendDiag1_zero_succ d' B' M' N' (pred k) hkpos))).eqTrans embed_zero)
          simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
            subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1] using
            hbody.wk.eqTrans ((qmul_congr hY (.eqRefl _)).eqTrans (qmul_zero_left _))
      have hzero := sum_zero_of_terms scalarBody (succ N₂)
        (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) hzT
      have hR : Δ₂ ⊢[PRAAx]
          cell (extendDiag1 d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂) (var 1) (var 0) ≐ scalarZero :=
        (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp1).eqTrans
          (extendDiag1_zero_succ d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂ (pred (var 0)) hjpos.wk)
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding Y X (succ M₂) (succ N₂) (succ N₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hzero.eqTrans ((embed_congr hR).eqTrans embed_zero).eqSymm))
    · ipra_scope _ _ Δ₂
      have hipos : Δ₂ ⊢[PRAAx] lt (pred i) M₂ :=
        Order.le_of_lt_succ (lt_congr hiS (.eqRefl _) hi.wk.wk)
      have hshift := GaussianRationalFiniteSum.sum_shift_first (Γ := Δ₂) scalarBody N₂
        (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0))
      have hz0 : Δ₂ ⊢[PRAAx] inst2 scalarBody zero
          (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) ≐ qzero := by
        have hbody := scalar_body_at (Γ := Δ₂) (matrix Y (succ M₂) (succ N₂))
          (matrix X (succ N₂) (succ N₂)) (var 1) (var 0) zero
        have hX : Δ₂ ⊢[PRAAx] cell (matrix X (succ N₂) (succ N₂)) zero (var 0) ≐ qzero :=
          (matrix_lookup X (succ N₂) (succ N₂) zero (var 0)
            (Order.lt_succ_of_le (zero_le N₂)) hj.wk.wk).eqTrans
            ((embed_congr ((cell_congr (.eqRefl X) (.eqRefl zero) Prf.hyp1).eqTrans
              (extendDiag1_zero_succ scalarOne U₂ N₂ N₂ (pred (var 0)) hjpos.wk))).eqTrans embed_zero)
        exact hbody.eqTrans ((qmul_congr (.eqRefl _) hX).eqTrans (qmul_zero_right _))
      have htail : Δ₂ ⊢[PRAAx]
          sum (shiftBody scalarBody) N₂
            (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) ≐
          scalarDot (matrix B₂ M₂ N₂) (matrix U₂ N₂ N₂) N₂ (pred (var 1)) (pred (var 0)) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded (shiftBody scalarBody) scalarBody N₂ _ _ ?_
        ipra_enter [hk] with [hi' := hiS, hj' := hjS, hipos' := hipos, hjpos' := hjTail]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, PTm.subst_pred, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [M' := M₂, N' := N₂, U' := U₂, d' := d₂, B' := B₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hY := (matrix_lookup (extendDiag1 d' B' M' N') (succ M') (succ N') i' (succ k)
          (lt_congr hi'.eqSymm (.eqRefl _) (Order.succ_le_succ hipos')) (Order.succ_le_succ Prf.hyp0)).eqTrans
          ((embed_congr ((cell_congr (.eqRefl _) hi' (.eqRefl (succ k))).eqTrans
            (extendDiag1_succ_succ d' B' M' N' (pred i') k hipos' Prf.hyp0))).eqTrans
            (matrix_lookup B' M' N' (pred i') k hipos' Prf.hyp0).eqSymm)
        have hX := (matrix_lookup (extendBlock1 U' N') (succ N') (succ N') (succ k) j'
          (Order.succ_le_succ Prf.hyp0) (lt_congr hj'.eqSymm (.eqRefl _) (Order.succ_le_succ hjpos'))).eqTrans
          ((embed_congr ((cell_congr (.eqRefl _) (.eqRefl (succ k)) hj').eqTrans
            (extendDiag1_succ_succ scalarOne U' N' N' k (pred j') Prf.hyp0 hjpos'))).eqTrans
            (matrix_lookup U' N' N' k (pred j') Prf.hyp0 hjpos').eqSymm)
        have hbodyL := scalar_body_at (Γ := Δ') (matrix (extendDiag1 d' B' M' N') (succ M') (succ N'))
          (matrix (extendBlock1 U' N') (succ N') (succ N')) i' j' (succ k)
        have hbodyR := scalar_body_at (Γ := Δ') (matrix B' M' N') (matrix U' N' N')
          (pred i') (pred j') k
        have hAll : Δ' ⊢[PRAAx] inst2 (shiftBody scalarBody) k
            (scalarData (matrix (extendDiag1 d' B' M' N') (succ M') (succ N'))
              (matrix (extendBlock1 U' N') (succ N') (succ N')) i' j') ≐
            inst2 scalarBody k (scalarData (matrix B' M' N') (matrix U' N' N') (pred i') (pred j')) := by
          rw [inst2_shiftBody]
          exact hbodyL.eqTrans ((qmul_congr hY hX).eqTrans hbodyR.eqSymm)
        simpa only [Δ', X, Y, M', N', U', d', B', i', j', k, Syn.shift, PTm.subst_succ,
          subst_scalarData, subst_matrix, subst_extendBlock1, subst_extendDiag1, PTm.subst_pred,
          RationalGaussianEmbedding.subst_scalarOne] using hAll
      have hdot : Δ₂ ⊢[PRAAx]
          scalarDot (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (succ N₂) (var 1) (var 0) ≐
          embed (cell (matMul B₂ U₂ M₂ N₂ N₂) (pred (var 1)) (pred (var 0))) :=
        hshift.eqTrans ((qadd_congr hz0 htail).eqTrans
          ((qzero_add _ (qsum_canonical scalarBody N₂ _)).eqTrans
            (matMul_cell_embedding B₂ U₂ M₂ N₂ N₂ (pred (var 1)) (pred (var 0)) hipos hjpos.wk).eqSymm))
      have hR := (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp1).eqTrans
        (extendDiag1_succ_succ d₂ (matMul B₂ U₂ M₂ N₂ N₂) M₂ N₂ (pred (var 1)) (pred (var 0)) hipos hjpos.wk)
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding Y X (succ M₂) (succ N₂) (succ N₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hdot.eqTrans (embed_congr hR.eqSymm)))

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
  ipra_scope [i, j] _ Δ shifting [A₂ := A, B₂ := B, C₂ := C, D₂ := D, p₂ := p, q₂ := q]
  let X := blockDiagMat A₂ B₂ p₂ q₂
  let Y := blockDiagMat C₂ D₂ p₂ q₂
  let Z := blockDiagMat (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
  have splitSum (Δ' : List (Fm PTm (n + 2))) (s1 s2 : PTm (n + 2)) :
      Δ' ⊢[PRAAx] scalarDot s1 s2 (p₂ + q₂) (var 1) (var 0) ≐
        qadd (scalarDot s1 s2 p₂ (var 1) (var 0))
          (sum (addShiftBody scalarBody) q₂ (pairT p₂ (scalarData s1 s2 (var 1) (var 0)))) :=
    qsum_split scalarBody p₂ q₂ (scalarData s1 s2 (var 1) (var 0))
  ipra_cases (lt_or_le i p₂) as [top, bottom] with [hi₁ := hi, hj₁ := hj]
  · ipra_scope _ _ Δ₁
    have hzTail : Δ₁ ⊢[PRAAx] zeroTerms (addShiftBody scalarBody) q₂
        (pairT p₂ (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) := by
      ipra_enter [hk] with [hi' := top]
        using [Δ, Δ₁, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
      ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
      let i' : PTm (n + 3) := var 2
      let j' : PTm (n + 3) := var 1
      have hX0 : Δ' ⊢[PRAAx]
          cell (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q')) i' (p' + k) ≐ qzero :=
        (matrix_lookup _ (p' + q') (p' + q') i' (p' + k) (Order.lt_add_right q' hi')
          (Order.add_lt_add_left p' Prf.hyp0)).eqTrans
          ((embed_congr (blockDiagMat_tr A' B' p' q' i' (p' + k) hi' (le_add_right p' k)
            (Order.add_lt_add_left p' Prf.hyp0))).eqTrans embed_zero)
      have had := addShiftBody_at (Γ := Δ') scalarBody p' k
        (scalarData (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
          (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j')
      have hbody := scalar_body_at (Γ := Δ')
        (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
        (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' (p' + k)
      have hz := had.eqTrans (hbody.eqTrans ((qmul_congr hX0 (.eqRefl _)).eqTrans (qmul_zero_left _)))
      simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_pairT,
        subst_scalarData, subst_matrix, subst_blockDiagMat, PTm.subst_add] using hz
    have hZ2 := sum_zero_of_terms (addShiftBody scalarBody) q₂ _ hzTail
    have hFirst := (splitSum Δ₁ (matrix X (p₂ + q₂) (p₂ + q₂))
      (matrix Y (p₂ + q₂) (p₂ + q₂))).eqTrans
      ((qadd_congr (.eqRefl _) hZ2).eqTrans (qadd_zero_right _ (qsum_canonical _ _ _)))
    ipra_cases (lt_or_le j p₂) as [left, right] with [top, hj₁]
    · ipra_scope _ _ Δ₂
      have hdot : Δ₂ ⊢[PRAAx] scalarDot (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) p₂ (var 1) (var 0) ≐
          scalarDot (matrix A₂ p₂ p₂) (matrix C₂ p₂ p₂) p₂ (var 1) (var 0) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody p₂ _ _ ?_
        ipra_enter [hk] with [hi' := top, hj' := left]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hX := (matrix_lookup (blockDiagMat A' B' p' q') (p' + q') (p' + q') i' k
          (Order.lt_add_right q' hi') (Order.lt_add_right q' Prf.hyp0)).eqTrans
          ((embed_congr (blockDiagMat_tl A' B' p' q' i' k hi' Prf.hyp0)).eqTrans
            (matrix_lookup A' p' p' i' k hi' Prf.hyp0).eqSymm)
        have hY := (matrix_lookup (blockDiagMat C' D' p' q') (p' + q') (p' + q') k j'
          (Order.lt_add_right q' Prf.hyp0) (Order.lt_add_right q' hj')).eqTrans
          ((embed_congr (blockDiagMat_tl C' D' p' q' k j' Prf.hyp0 hj')).eqTrans
            (matrix_lookup C' p' p' k j' Prf.hyp0 hj').eqSymm)
        have hbodyL := scalar_body_at (Γ := Δ')
          (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
          (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' k
        have hbodyR := scalar_body_at (Γ := Δ') (matrix A' p' p') (matrix C' p' p') i' j' k
        simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_scalarData,
          subst_matrix, subst_blockDiagMat, PTm.subst_add] using
          hbodyL.eqTrans ((qmul_congr hX hY).eqTrans hbodyR.eqSymm)
      have hemb := (matMul_cell_embedding X Y (p₂ + q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0)
        hi.wk.wk hj.wk.wk).eqTrans (hFirst.wk.eqTrans (hdot.eqTrans
          (matMul_cell_embedding A₂ C₂ p₂ p₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm))
      exact (embed_eq_iff _ _).iffMp (hemb.eqTrans
        (embed_congr (blockDiagMat_tl (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
          (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm))
    · ipra_scope _ _ Δ₂
      have hzHead : Δ₂ ⊢[PRAAx] zeroTerms scalarBody p₂
          (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
            (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0)) := by
        ipra_enter [hk] with [hpj' := right, hjlt' := hj₁]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hY0 : Δ' ⊢[PRAAx]
            cell (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) k j' ≐ qzero :=
          (matrix_lookup _ (p' + q') (p' + q') k j' (Order.lt_add_right q' Prf.hyp0) hjlt').eqTrans
            ((embed_congr (blockDiagMat_tr C' D' p' q' k j' Prf.hyp0 hpj' hjlt')).eqTrans embed_zero)
        have hbody := scalar_body_at (Γ := Δ')
          (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
          (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' k
        simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_scalarData,
          subst_matrix, subst_blockDiagMat, PTm.subst_add] using
          hbody.eqTrans ((qmul_congr (.eqRefl _) hY0).eqTrans (qmul_zero_right _))
      have hZ1 := sum_zero_of_terms scalarBody p₂ _ hzHead
      have hR := blockDiagMat_tr (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
        (var 1) (var 0) Prf.hyp1 Prf.hyp0 hj.wk.wk
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding X Y (p₂ + q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hFirst.wk.eqTrans (hZ1.eqTrans
            ((embed_congr hR).eqTrans embed_zero).eqSymm)))
  · ipra_scope _ _ Δ₁
    have hzHead : Δ₁ ⊢[PRAAx] zeroTerms scalarBody p₂
        (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0)) := by
      ipra_enter [hk] with [hpi' := bottom, hilt' := hi₁]
        using [Δ, Δ₁, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
      ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
      let i' : PTm (n + 3) := var 2
      let j' : PTm (n + 3) := var 1
      have hX0 : Δ' ⊢[PRAAx]
          cell (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q')) i' k ≐ qzero :=
        (matrix_lookup _ (p' + q') (p' + q') i' k hilt' (Order.lt_add_right q' Prf.hyp0)).eqTrans
          ((embed_congr (blockDiagMat_bl A' B' p' q' i' k hpi' hilt' Prf.hyp0)).eqTrans embed_zero)
      have hbody := scalar_body_at (Γ := Δ')
        (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
        (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' k
      simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_scalarData,
        subst_matrix, subst_blockDiagMat, PTm.subst_add] using
        hbody.eqTrans ((qmul_congr hX0 (.eqRefl _)).eqTrans (qmul_zero_left _))
    have hZ1 := sum_zero_of_terms scalarBody p₂ _ hzHead
    have hTailOnly : Δ₁ ⊢[PRAAx] scalarDot (matrix X (p₂ + q₂) (p₂ + q₂))
        (matrix Y (p₂ + q₂) (p₂ + q₂)) (p₂ + q₂) (var 1) (var 0) ≐
        sum (addShiftBody scalarBody) q₂ (pairT p₂
          (scalarData (matrix X (p₂ + q₂) (p₂ + q₂)) (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) :=
      (splitSum Δ₁ (matrix X (p₂ + q₂) (p₂ + q₂))
        (matrix Y (p₂ + q₂) (p₂ + q₂))).eqTrans
        ((qadd_congr hZ1 (.eqRefl _)).eqTrans (qzero_add _ (qsum_canonical _ _ _)))
    ipra_cases (lt_or_le j p₂) as [left, right] with [bottom, hi₁, hj₁]
    · ipra_scope _ _ Δ₂
      have hzTail : Δ₂ ⊢[PRAAx] zeroTerms (addShiftBody scalarBody) q₂
          (pairT p₂ (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
            (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) := by
        ipra_enter [hk] with [hj' := left]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hY0 : Δ' ⊢[PRAAx]
            cell (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) (p' + k) j' ≐ qzero :=
          (matrix_lookup _ (p' + q') (p' + q') (p' + k) j' (Order.add_lt_add_left p' Prf.hyp0)
            (Order.lt_add_right q' hj')).eqTrans
            ((embed_congr (blockDiagMat_bl C' D' p' q' (p' + k) j' (le_add_right p' k)
              (Order.add_lt_add_left p' Prf.hyp0) hj')).eqTrans embed_zero)
        have had := addShiftBody_at (Γ := Δ') scalarBody p' k
          (scalarData (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
            (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j')
        have hbody := scalar_body_at (Γ := Δ')
          (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
          (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' (p' + k)
        have hz := had.eqTrans (hbody.eqTrans ((qmul_congr (.eqRefl _) hY0).eqTrans (qmul_zero_right _)))
        simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_pairT,
          subst_scalarData, subst_matrix, subst_blockDiagMat, PTm.subst_add] using hz
      have hZ2 := sum_zero_of_terms (addShiftBody scalarBody) q₂ _ hzTail
      have hR := blockDiagMat_bl (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
        (var 1) (var 0) Prf.hyp1 hi.wk.wk Prf.hyp0
      exact (embed_eq_iff _ _).iffMp
        ((matMul_cell_embedding X Y (p₂ + q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0)
          hi.wk.wk hj.wk.wk).eqTrans (hTailOnly.wk.eqTrans (hZ2.eqTrans
            ((embed_congr hR).eqTrans embed_zero).eqSymm)))
    · ipra_scope _ _ Δ₂
      have hiq : Δ₂ ⊢[PRAAx] lt (monus (var 1) p₂) q₂ := Order.monus_lt_of_le_of_lt_add Prf.hyp1 hi.wk.wk
      have hjq : Δ₂ ⊢[PRAAx] lt (monus (var 0) p₂) q₂ := Order.monus_lt_of_le_of_lt_add Prf.hyp0 hj.wk.wk
      have hdot : Δ₂ ⊢[PRAAx]
          sum (addShiftBody scalarBody) q₂ (pairT p₂
            (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
              (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) ≐
          scalarDot (matrix B₂ q₂ q₂) (matrix D₂ q₂ q₂) q₂ (monus (var 1) p₂) (monus (var 0) p₂) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded (addShiftBody scalarBody) scalarBody q₂ _ _ ?_
        ipra_enter [hk] with [hpi' := bottom, hpj' := right, hilt' := hi₁, hjlt' := hj₁]
          using [Δ, Δ₁, Δ₂, i, j, subst_lt, subst_le, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        ipra_scope k _ Δ' shifting [A' := A₂, B' := B₂, C' := C₂, D' := D₂, p' := p₂, q' := q₂]
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        have hiq' : Δ' ⊢[PRAAx] lt (monus i' p') q' := Order.monus_lt_of_le_of_lt_add hpi' hilt'
        have hjq' : Δ' ⊢[PRAAx] lt (monus j' p') q' := Order.monus_lt_of_le_of_lt_add hpj' hjlt'
        have hX := (matrix_lookup (blockDiagMat A' B' p' q') (p' + q') (p' + q') i' (p' + k)
          hilt' (Order.add_lt_add_left p' Prf.hyp0)).eqTrans
          ((embed_congr ((blockDiagMat_br A' B' p' q' i' (p' + k) hpi' hilt'
            (le_add_right p' k) (Order.add_lt_add_left p' Prf.hyp0)).eqTrans
            (cell_congr (.eqRefl B') (.eqRefl (monus i' p')) (add_monus' k p')))).eqTrans
            (matrix_lookup B' q' q' (monus i' p') k hiq' Prf.hyp0).eqSymm)
        have hY := (matrix_lookup (blockDiagMat C' D' p' q') (p' + q') (p' + q') (p' + k) j'
          (Order.add_lt_add_left p' Prf.hyp0) hjlt').eqTrans
          ((embed_congr ((blockDiagMat_br C' D' p' q' (p' + k) j'
            (le_add_right p' k) (Order.add_lt_add_left p' Prf.hyp0) hpj' hjlt').eqTrans
            (cell_congr (.eqRefl D') (add_monus' k p') (.eqRefl (monus j' p'))))).eqTrans
            (matrix_lookup D' q' q' k (monus j' p') Prf.hyp0 hjq').eqSymm)
        have had := addShiftBody_at (Γ := Δ') scalarBody p' k
          (scalarData (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
            (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j')
        have hbodyL := scalar_body_at (Γ := Δ')
          (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q'))
          (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) i' j' (p' + k)
        have hbodyR := scalar_body_at (Γ := Δ') (matrix B' q' q') (matrix D' q' q')
          (monus i' p') (monus j' p') k
        have hAll := had.eqTrans (hbodyL.eqTrans ((qmul_congr hX hY).eqTrans hbodyR.eqSymm))
        simpa only [Δ', X, Y, A', B', C', D', p', q', i', j', k, Syn.shift, subst_pairT,
          subst_scalarData, subst_matrix, subst_blockDiagMat, PTm.subst_add, PTm.subst_monus] using hAll
      have hR := blockDiagMat_br (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
        (var 1) (var 0) Prf.hyp1 hi.wk.wk Prf.hyp0 hj.wk.wk
      have hemb := (matMul_cell_embedding X Y (p₂ + q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0)
        hi.wk.wk hj.wk.wk).eqTrans (hTailOnly.wk.eqTrans (hdot.eqTrans
          (matMul_cell_embedding B₂ D₂ q₂ q₂ q₂ (monus (var 1) p₂) (monus (var 0) p₂) hiq hjq).eqSymm))
      exact (embed_eq_iff _ _).iffMp (hemb.eqTrans (embed_congr hR.eqSymm))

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
  let c := shiftPermIdx p q i
  have hc : Γ ⊢[PRAAx] lt c (p + q) := shiftPermIdx_lt_bound p q i hi
  have hit : Γ ⊢[PRAAx] inst2 scalarBody c
      (scalarData (matrix (shiftPermMat p q) (p + q) (p + q)) (matrix A (p + q) N) i j) ≐
      embed (cell A c j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (shiftPermMat p q) (p + q) (p + q))
      (matrix A (p + q) N) i j c
    have hP := (matrix_lookup (shiftPermMat p q) (p + q) (p + q) i c hi hc).eqTrans
      ((embed_congr ((shiftPermMat_at p q i c hi hc).eqTrans (condVal_one (isEq_self c)))).eqTrans embed_one)
    have hA := matrix_lookup A (p + q) N c j hc hj
    exact hbody.eqTrans ((qmul_congr hP hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (p + q)) ⟶ neg (var 0 ≐ Syn.shift c) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (shiftPermMat p q) (p + q) (p + q)) (matrix A (p + q) N) i j)) ≐
        qzero) := by
    ipra_enter [hk, hne] with [hi] using [c, subst_shiftPermIdx, subst_scalarData, subst_matrix,
      subst_shiftPermMat]
    ipra_scope k _ Δ shifting [A, p, q, N, i, j]
    have hP := (matrix_lookup (shiftPermMat p' q') (p' + q') (p' + q') i' k hi hk).eqTrans
      ((embed_congr ((shiftPermMat_at p' q' i' k hi hk).eqTrans
        (condVal_zero (isEq_of_ne (.impI (hne.wk.impE Prf.hyp0.eqSymm)))))).eqTrans embed_zero)
    exact (scalar_body_at (Γ := Δ) (matrix (shiftPermMat p' q') (p' + q') (p' + q'))
      (matrix A' (p' + q') N') i' j' k).eqTrans ((qmul_congr hP (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_single_term scalarBody (p + q) c
    (scalarData (matrix (shiftPermMat p q) (p + q) (p + q)) (matrix A (p + q) N) i j)
    (embed (cell A c j)) hc (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (shiftPermMat p q) A (p + q) (p + q) N i j hi hj).eqTrans hsum)

theorem matMul_shiftPermInv_right (A M p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (shiftPermInvMat p q) M (p + q) (p + q)) i j)
      (cell A i (shiftPermIdx p q j)) := by
  let c := shiftPermIdx p q j
  have hc : Γ ⊢[PRAAx] lt c (p + q) := shiftPermIdx_lt_bound p q j hj
  have hit : Γ ⊢[PRAAx] inst2 scalarBody c
      (scalarData (matrix A M (p + q)) (matrix (shiftPermInvMat p q) (p + q) (p + q)) i j) ≐
      embed (cell A i c) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M (p + q))
      (matrix (shiftPermInvMat p q) (p + q) (p + q)) i j c
    have hA := matrix_lookup A M (p + q) i c hi hc
    have hQ := (matrix_lookup (shiftPermInvMat p q) (p + q) (p + q) c j hc hj).eqTrans
      ((embed_congr ((shiftPermInvMat_at p q c j hc hj).eqTrans (condVal_one (isEq_self c)))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hQ).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (p + q)) ⟶ neg (var 0 ≐ Syn.shift c) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M (p + q)) (matrix (shiftPermInvMat p q) (p + q) (p + q)) i j)) ≐
        qzero) := by
    ipra_enter [hk, hne] with [hj] using [c, subst_shiftPermIdx, subst_scalarData, subst_matrix,
      subst_shiftPermInvMat]
    ipra_scope k _ Δ shifting [A, M, p, q, i, j]
    have hQ := (matrix_lookup (shiftPermInvMat p' q') (p' + q') (p' + q') k j' hk hj).eqTrans
      ((embed_congr ((shiftPermInvMat_at p' q' k j' hk hj).eqTrans
        (condVal_zero (isEq_of_ne hne)))).eqTrans embed_zero)
    exact (scalar_body_at (Γ := Δ) (matrix A' M' (p' + q'))
      (matrix (shiftPermInvMat p' q') (p' + q') (p' + q')) i' j' k).eqTrans
      ((qmul_congr (.eqRefl _) hQ).eqTrans (qmul_zero_right _))
  have hsum := qsum_single_term scalarBody (p + q) c
    (scalarData (matrix A M (p + q)) (matrix (shiftPermInvMat p q) (p + q) (p + q)) i j)
    (embed (cell A i c)) hc (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (shiftPermInvMat p q) M (p + q) (p + q) i j hi hj).eqTrans hsum)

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
