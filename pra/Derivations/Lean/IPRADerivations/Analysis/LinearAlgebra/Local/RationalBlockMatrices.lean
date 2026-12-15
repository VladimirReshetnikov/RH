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

/-! ## Arithmetic & Order Helpers -/

private theorem ipra_zero_add (b : PTm n) : Γ ⊢[PRAAx] zero + b ≐ b :=
  LeanProofs.IPRA.zero_add b

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a :=
  LeanProofs.IPRA.add_comm a b

private theorem ipra_add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] a + b + c ≐ a + (b + c) :=
  LeanProofs.IPRA.add_assoc a b c

private theorem ipra_le_add_right (a c : PTm n) : Γ ⊢[PRAAx] le a (a + c) :=
  LeanProofs.IPRA.le_add_right a c

private theorem ipra_le_add_left (a c : PTm n) : Γ ⊢[PRAAx] le a (c + a) :=
  LeanProofs.IPRA.le_add_left a c

private theorem ipra_add_le_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (c + a) (c + b) :=
  LeanProofs.IPRA.add_le_add_left c h

private theorem ipra_le_of_add_le_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + c) (b + c)) : Γ ⊢[PRAAx] le a b :=
  LeanProofs.IPRA.le_of_add_le_add_right h

private theorem ipra_monus_congr {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] monus a b ≐ monus a' b' := by
  ipra_congr (monus (var 0) (var 1) : PTm 2) with [ha, hb]

private theorem ipra_monus_zero (a : PTm n) : Γ ⊢[PRAAx] monus a zero ≐ a :=
  (ipra_monus_congr (ipra_add_zero a).eqSymm (.eqRefl zero)).eqTrans (add_monus a zero)

private theorem ipra_monus_add_left (p j : PTm n) : Γ ⊢[PRAAx] monus (p + j) p ≐ j :=
  (ipra_monus_congr (ipra_add_comm p j) (.eqRefl p)).eqTrans (add_monus j p)

private theorem ipra_add_lt_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (add_succ c a) (.eqRefl (c + b)) (ipra_add_le_add_left c h)

private theorem ipra_lt_of_add_lt_add_left {a b c : PTm n}
    (h : Γ ⊢[PRAAx] lt (c + a) (c + b)) : Γ ⊢[PRAAx] lt a b :=
  ipra_le_of_add_le_add_right (le_congr ((add_succ c a).eqSymm.eqTrans (ipra_add_comm c (succ a)))
    (ipra_add_comm c b) h)

private theorem ipra_add_monus_lt {p q j : PTm n} (hpj : Γ ⊢[PRAAx] le p j)
    (hj : Γ ⊢[PRAAx] lt j (p + q)) : Γ ⊢[PRAAx] lt (monus j p) q :=
  ipra_lt_of_add_lt_add_left (lt_congr (eq_add_of_le hpj) (.eqRefl (p + q)) hj)

private theorem ipra_lt_add_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt a (b + c) :=
  lt_of_lt_of_le h (ipra_le_add_right b c)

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
      ((ipra_add_comm one i).eqTrans ((add_succ i zero).eqTrans (congrSucc (ipra_add_zero i))))
      ((ipra_add_comm one j).eqTrans ((add_succ j zero).eqTrans (congrSucc (ipra_add_zero j)))))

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
  refine integralRect_intro p (extendBlock1 B m) (succ m) (succ m) ?_
  simp only [Syn.shift, subst_extendBlock1]
  let p₂ := Syn.shift (Syn.shift p)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (succ m₂) :: lt (var 1) (succ m₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ m₂ m₂ := by
    simpa only [Δ, p₂, B₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hB.shift.shift.wk.wk
  refine .orE (zero_or_succ (var 1)) ?_ ?_
  · refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hzz : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne B₂ m₂ m₂) (var 1) (var 0) ≐ scalarOne :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_zero_zero scalarOne B₂ m₂ m₂)
      exact integral_congr (.eqRefl p₂) hzz.eqSymm (integral_one p₂ hp₂.wk.wk)
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
      have hzs := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_zero_succ scalarOne B₂ m₂ m₂ (pred (var 0)) hjpos)
      exact integral_congr (.eqRefl p₂) hzs.eqSymm (integral_zero p₂ hp₂.wk.wk)
  · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] lt (pred (var 1)) m₂ :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp1.wk)
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hsz : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne B₂ m₂ m₂) (var 1) (var 0) ≐ scalarZero :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_succ_zero scalarOne B₂ m₂ m₂ (pred (var 1)) hipos.wk)
      exact integral_congr (.eqRefl p₂) hsz.eqSymm (integral_zero p₂ hp₂.wk.wk)
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
      have hss := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_succ_succ scalarOne B₂ m₂ m₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos)
      exact integral_congr (.eqRefl p₂) hss.eqSymm (integralRect_at hB₂.wk.wk hipos.wk hjpos)

theorem wellFormedRect_extendBlock1 (B m : PTm n) (hB : Γ ⊢[PRAAx] wellFormedRect B m m) :
    Γ ⊢[PRAAx] wellFormedRect (extendBlock1 B m) (succ m) (succ m) := by
  refine wellFormedRect_intro (extendBlock1 B m) (succ m) (succ m) ?_
  simp only [Syn.shift, subst_extendBlock1]
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (succ m₂) :: lt (var 1) (succ m₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hB₂ : Δ ⊢[PRAAx] wellFormedRect B₂ m₂ m₂ := by
    simpa only [Δ, B₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_wellFormedRect,
      Syn.shift] using hB.shift.shift.wk.wk
  refine .orE (zero_or_succ (var 1)) ?_ ?_
  · refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hzz : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne B₂ m₂ m₂) (var 1) (var 0) ≐ scalarOne :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_zero_zero scalarOne B₂ m₂ m₂)
      exact wellFormed_congr hzz wellFormed_scalarOne
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
      have hzs := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_zero_succ scalarOne B₂ m₂ m₂ (pred (var 0)) hjpos)
      exact wellFormed_congr hzs wellFormed_scalarZero
  · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] lt (pred (var 1)) m₂ :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp1.wk)
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hsz : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne B₂ m₂ m₂) (var 1) (var 0) ≐ scalarZero :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_succ_zero scalarOne B₂ m₂ m₂ (pred (var 1)) hipos.wk)
      exact wellFormed_congr hsz wellFormed_scalarZero
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
      have hss := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_succ_succ scalarOne B₂ m₂ m₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos)
      exact wellFormed_congr hss (wellFormedRect_at hB₂.wk.wk hipos.wk hjpos)

theorem extendBlock1_identity (m : PTm n) :
    Γ ⊢[PRAAx] matEq (extendBlock1 (identityMat m) m) (identityMat (succ m)) (succ m) (succ m) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_extendBlock1, subst_identityMat]
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (succ m₂) :: lt (var 1) (succ m₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) (succ m₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) (succ m₂) := Prf.hyp0
  refine .orE (zero_or_succ (var 1)) ?_ ?_
  · refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hL : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne (identityMat m₂) m₂ m₂) (var 1) (var 0) ≐ scalarOne :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_zero_zero scalarOne (identityMat m₂) m₂ m₂)
      have hR : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (identityMat (succ m₂)) (var 1) (var 0) ≐ scalarOne :=
        identityMat_diag (succ m₂) (var 1) (var 0) hi.wk.wk hj.wk.wk
          (Prf.hyp1.eqTrans Prf.hyp0.eqSymm)
      exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) hj.wk.wk)
      have hL := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_zero_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 0)) hjpos)
      have hne : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx] neg (var 1 ≐ var 0) :=
        .impI (succ_ne_zero (Prf.hyp0.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans Prf.hyp1.wk)))
      have hR := identityMat_off (succ m₂) (var 1) (var 0) hi.wk.wk hj.wk.wk hne
      exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
  · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] lt (pred (var 1)) m₂ :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) hi.wk)
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · have hL : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          cell (extendDiag1 scalarOne (identityMat m₂) m₂ m₂) (var 1) (var 0) ≐ scalarZero :=
        (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
          (extendDiag1_succ_zero scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) hipos.wk)
      have hne : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] neg (var 1 ≐ var 0) :=
        .impI (succ_ne_zero (Prf.hyp1.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans Prf.hyp0.wk)))
      have hR := identityMat_off (succ m₂) (var 1) (var 0) hi.wk.wk hj.wk.wk hne
      exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          lt (pred (var 0)) m₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) hj.wk.wk)
      have hL := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (extendDiag1_succ_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos)
      have hI := identityMat_at m₂ (pred (var 1)) (pred (var 0)) hipos.wk hjpos
      have hR : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
          cell (identityMat (succ m₂)) (var 1) (var 0) ≐
          condVal (isEq (pred (var 1)).succ (pred (var 0)).succ) scalarOne scalarZero :=
        (identityMat_at (succ m₂) (var 1) (var 0) hi.wk.wk hj.wk.wk).eqTrans
          (condVal_congr (isEq_congr Prf.hyp1 Prf.hyp0) (.eqRefl _) (.eqRefl _))
      refine .orE (eq_or_ne (pred (var 1)) (pred (var 0))) ?_ ?_
      · have h1 : ((pred (var 1) ≐ pred (var 0)) :: (var 0 ≐ (pred (var 0)).succ) ::
              (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
            cell (extendDiag1 scalarOne (identityMat m₂) m₂ m₂) (var 1) (var 0) ≐
            condVal (isEq (pred (var 1)).succ (pred (var 0)).succ) scalarOne scalarZero :=
          hL.wk.eqTrans ((hI.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqTrans
            (condVal_one (isEq_of_eq (congrSucc Prf.hyp0))).eqSymm)
        exact rationalEq_of_eq (h1.eqTrans hR.wk.eqSymm)
      · have hneS : (neg (pred (var 1) ≐ pred (var 0)) :: (var 0 ≐ (pred (var 0)).succ) ::
            (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] neg ((pred (var 1)).succ ≐ (pred (var 0)).succ) :=
          .impI (.impE Prf.hyp0.wk (succ_inj Prf.hyp0))
        have h1 : (neg (pred (var 1) ≐ pred (var 0)) :: (var 0 ≐ (pred (var 0)).succ) ::
              (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
            cell (extendDiag1 scalarOne (identityMat m₂) m₂ m₂) (var 1) (var 0) ≐
            condVal (isEq (pred (var 1)).succ (pred (var 0)).succ) scalarOne scalarZero :=
          hL.wk.eqTrans ((hI.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqTrans
            (condVal_zero (isEq_of_ne hneS)).eqSymm)
        exact rationalEq_of_eq (h1.eqTrans hR.wk.eqSymm)

theorem matMul_extendBlock1_left (U d B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extendBlock1 U M) (extendDiag1 d B M N) (succ M) (succ M) (succ N))
      (extendDiag1 d (matMul U B M M N) M N) (succ M) (succ N) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_extendBlock1, subst_extendDiag1]
  let U₂ := Syn.shift (Syn.shift U)
  let d₂ := Syn.shift (Syn.shift d)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) (succ N₂) :: lt (var 1) (succ M₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  let X := extendBlock1 U₂ M₂
  let Y := extendDiag1 d₂ B₂ M₂ N₂
  have hi : Δ ⊢[PRAAx] lt (var 1) (succ M₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) (succ N₂) := Prf.hyp0
  refine .orE (zero_or_succ (var 1)) ?_ ?_
  · let Δ₁ := (var 1 ≐ zero) :: Δ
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
      ipra_enter [hk]
      refine .impI ?_
      let M' := Syn.shift M₂
      let U' := Syn.shift U₂
      let k : PTm (n + 3) := var 0
      let i' : PTm (n + 3) := var 2
      let Δ' := neg (k ≐ zero) :: lt k (succ M') :: Δ₁.map Fm.shift
      have hi0 : Δ' ⊢[PRAAx] i' ≐ zero := by
        simpa only [Δ', i', Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero, Syn.shift,
          Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 1 ≐ zero).shift.wk.wk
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
  · let Δ₁ := (var 1 ≐ (pred (var 1)).succ) :: Δ
    have hipos : Δ₁ ⊢[PRAAx] lt (pred (var 1)) M₂ :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ M₂)) hi.wk)
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · let Δ₂ := (var 0 ≐ zero) :: Δ₁
      have hzT : Δ₂ ⊢[PRAAx] zeroTerms scalarBody (succ M₂)
          (scalarData (matrix X (succ M₂) (succ M₂)) (matrix Y (succ M₂) (succ N₂)) (var 1) (var 0)) := by
        ipra_enter [hk]
        let M' := Syn.shift M₂
        let N' := Syn.shift N₂
        let U' := Syn.shift U₂
        let d' := Syn.shift d₂
        let B' := Syn.shift B₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k (succ M') :: Δ₂.map Fm.shift
        have hj0 : Δ' ⊢[PRAAx] j' ≐ zero := by
          simpa only [Δ', j', Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] var 0 ≐ zero).shift.wk
        have hi' : Δ' ⊢[PRAAx] i' ≐ (pred i').succ := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, i', Fm.shift, Fm.subst_eq, PTm.subst_succ,
            PTm.subst_pred, Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using
            (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 1 ≐ (pred (var 1)).succ).shift.wk.wk
        have hipos' : Δ' ⊢[PRAAx] lt (pred i') M' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, i', M', Fm.shift, subst_lt, PTm.subst_pred,
            Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using hipos.shift.wk.wk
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
    · let Δ₂ := (var 0 ≐ (pred (var 0)).succ) :: Δ₁
      have hjpos : Δ₂ ⊢[PRAAx] lt (pred (var 0)) N₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ N₂)) hj.wk.wk)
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
        ipra_enter [hk]
        let M' := Syn.shift M₂
        let N' := Syn.shift N₂
        let U' := Syn.shift U₂
        let d' := Syn.shift d₂
        let B' := Syn.shift B₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k M' :: Δ₂.map Fm.shift
        have hi' : Δ' ⊢[PRAAx] i' ≐ (pred i').succ := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, i', Fm.shift, Fm.subst_eq, PTm.subst_succ,
            PTm.subst_pred, Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using
            (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 1 ≐ (pred (var 1)).succ).shift.wk.wk
        have hj' : Δ' ⊢[PRAAx] j' ≐ (pred j').succ := by
          simpa only [Δ', j', Fm.shift, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using
            (Prf.hyp0 : Δ₂ ⊢[PRAAx] var 0 ≐ (pred (var 0)).succ).shift.wk
        have hipos' : Δ' ⊢[PRAAx] lt (pred i') M' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, i', M', Fm.shift, subst_lt, PTm.subst_pred,
            Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using hipos.shift.wk.wk
        have hjpos' : Δ' ⊢[PRAAx] lt (pred j') N' := by
          simpa only [Δ', j', N', Fm.shift, subst_lt, PTm.subst_pred, Syn.shift, Syn.subst_var,
            Fin.succ_zero_eq_one] using hjpos.shift.wk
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
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_extendDiag1, subst_extendBlock1]
  let d₂ := Syn.shift (Syn.shift d)
  let B₂ := Syn.shift (Syn.shift B)
  let U₂ := Syn.shift (Syn.shift U)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) (succ N₂) :: lt (var 1) (succ M₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  let Y := extendDiag1 d₂ B₂ M₂ N₂
  let X := extendBlock1 U₂ N₂
  have hi : Δ ⊢[PRAAx] lt (var 1) (succ M₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) (succ N₂) := Prf.hyp0
  refine .orE (zero_or_succ (var 0)) ?_ ?_
  · let Δ₁ := (var 0 ≐ zero) :: Δ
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
      ipra_enter [hk]
      refine .impI ?_
      let N' := Syn.shift N₂
      let U' := Syn.shift U₂
      let k : PTm (n + 3) := var 0
      let j' : PTm (n + 3) := var 1
      let Δ' := neg (k ≐ zero) :: lt k (succ N') :: Δ₁.map Fm.shift
      have hj0 : Δ' ⊢[PRAAx] j' ≐ zero := by
        simpa only [Δ', j', Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero, Syn.shift,
          Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 0 ≐ zero).shift.wk.wk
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
  · let Δ₁ := (var 0 ≐ (pred (var 0)).succ) :: Δ
    have hjpos : Δ₁ ⊢[PRAAx] lt (pred (var 0)) N₂ :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ N₂)) hj.wk)
    refine .orE (zero_or_succ (var 1)) ?_ ?_
    · let Δ₂ := (var 1 ≐ zero) :: Δ₁
      have hzT : Δ₂ ⊢[PRAAx] zeroTerms scalarBody (succ N₂)
          (scalarData (matrix Y (succ M₂) (succ N₂)) (matrix X (succ N₂) (succ N₂)) (var 1) (var 0)) := by
        ipra_enter [hk]
        let M' := Syn.shift M₂
        let N' := Syn.shift N₂
        let U' := Syn.shift U₂
        let d' := Syn.shift d₂
        let B' := Syn.shift B₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k (succ N') :: Δ₂.map Fm.shift
        have hi0 : Δ' ⊢[PRAAx] i' ≐ zero := by
          simpa only [Δ', i', Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero, Syn.shift,
            Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] var 1 ≐ zero).shift.wk
        have hj' : Δ' ⊢[PRAAx] j' ≐ (pred j').succ := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, j', Fm.shift, Fm.subst_eq, PTm.subst_succ,
            PTm.subst_pred, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
            (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 0 ≐ (pred (var 0)).succ).shift.wk.wk
        have hjpos' : Δ' ⊢[PRAAx] lt (pred j') N' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, j', N', Fm.shift, subst_lt, PTm.subst_pred,
            Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using hjpos.shift.wk.wk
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
    · let Δ₂ := (var 1 ≐ (pred (var 1)).succ) :: Δ₁
      have hipos : Δ₂ ⊢[PRAAx] lt (pred (var 1)) M₂ :=
        Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ M₂)) hi.wk.wk)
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
        ipra_enter [hk]
        let M' := Syn.shift M₂
        let N' := Syn.shift N₂
        let U' := Syn.shift U₂
        let d' := Syn.shift d₂
        let B' := Syn.shift B₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k N' :: Δ₂.map Fm.shift
        have hi' : Δ' ⊢[PRAAx] i' ≐ (pred i').succ := by
          simpa only [Δ', i', Fm.shift, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, Syn.shift,
            Syn.subst_var, Fin.succ_one_eq_two] using
            (Prf.hyp0 : Δ₂ ⊢[PRAAx] var 1 ≐ (pred (var 1)).succ).shift.wk
        have hj' : Δ' ⊢[PRAAx] j' ≐ (pred j').succ := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, j', Fm.shift, Fm.subst_eq, PTm.subst_succ,
            PTm.subst_pred, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
            (Prf.hyp0 : Δ₁ ⊢[PRAAx] var 0 ≐ (pred (var 0)).succ).shift.wk.wk
        have hipos' : Δ' ⊢[PRAAx] lt (pred i') M' := by
          simpa only [Δ', i', M', Fm.shift, subst_lt, PTm.subst_pred, Syn.shift, Syn.subst_var,
            Fin.succ_one_eq_two] using hipos.shift.wk
        have hjpos' : Δ' ⊢[PRAAx] lt (pred j') N' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, j', N', Fm.shift, subst_lt, PTm.subst_pred,
            Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using hjpos.shift.wk.wk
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

theorem unimodular_extendBlock1 (p U V m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hu : Γ ⊢[PRAAx] unimodular p U V m) :
    Γ ⊢[PRAAx] unimodular p (extendBlock1 U m) (extendBlock1 V m) (succ m) := by
  have hiU := integralRect_extendBlock1 p U m hp (.andE₁ hu)
  have hiV := integralRect_extendBlock1 p V m hp (.andE₁ (.andE₂ hu))
  have hUV : Γ ⊢[PRAAx] matEq
      (matMul (extendBlock1 U m) (extendBlock1 V m) (succ m) (succ m) (succ m))
      (identityMat (succ m)) (succ m) (succ m) :=
    matEq_trans (extendBlock1_mul U V m)
      (matEq_trans (by
        refine matEq_intro _ _ _ _ ?_
        simp only [Syn.shift, subst_extendBlock1, subst_matMul, subst_identityMat]
        let U₂ := Syn.shift (Syn.shift U)
        let V₂ := Syn.shift (Syn.shift V)
        let m₂ := Syn.shift (Syn.shift m)
        let Δ := lt (var 0) (succ m₂) :: lt (var 1) (succ m₂) :: Γ.map (Fm.shift ∘ Fm.shift)
        have hUV₂ : Δ ⊢[PRAAx] matEq (matMul U₂ V₂ m₂ m₂ m₂) (identityMat m₂) m₂ m₂ := by
          simpa only [Δ, U₂, V₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq,
            subst_matMul, subst_identityMat, Syn.shift] using
            (.andE₁ (.andE₂ (.andE₂ hu)) : Γ ⊢[PRAAx] _).shift.shift.wk.wk
        refine .orE (zero_or_succ (var 1)) ?_ ?_
        · refine .orE (zero_or_succ (var 0)) ?_ ?_
          · exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_zero scalarOne (matMul U₂ V₂ m₂ m₂ m₂) m₂ m₂)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_zero_zero scalarOne (identityMat m₂) m₂ m₂)).eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
                lt (pred (var 0)) m₂ :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
            exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_succ scalarOne (matMul U₂ V₂ m₂ m₂ m₂) m₂ m₂ (pred (var 0)) hjpos)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_zero_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 0)) hjpos)).eqSymm)
        · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] lt (pred (var 1)) m₂ :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp1.wk)
          refine .orE (zero_or_succ (var 0)) ?_ ?_
          · exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_zero scalarOne (matMul U₂ V₂ m₂ m₂ m₂) m₂ m₂ (pred (var 1)) hipos.wk)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_succ_zero scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) hipos.wk)).eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
                lt (pred (var 0)) m₂ :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
            have hL := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_succ scalarOne (matMul U₂ V₂ m₂ m₂ m₂) m₂ m₂ (pred (var 1)) (pred (var 0))
                hipos.wk hjpos)
            have hR := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) (pred (var 0))
                hipos.wk hjpos)
            exact rationalEq_trans (rationalEq_of_eq hL)
              (rationalEq_trans (matEq_at hUV₂.wk.wk hipos.wk hjpos) (rationalEq_of_eq hR.eqSymm)))
        (extendBlock1_identity m))
  have hVU : Γ ⊢[PRAAx] matEq
      (matMul (extendBlock1 V m) (extendBlock1 U m) (succ m) (succ m) (succ m))
      (identityMat (succ m)) (succ m) (succ m) :=
    matEq_trans (extendBlock1_mul V U m)
      (matEq_trans (by
        refine matEq_intro _ _ _ _ ?_
        simp only [Syn.shift, subst_extendBlock1, subst_matMul, subst_identityMat]
        let U₂ := Syn.shift (Syn.shift U)
        let V₂ := Syn.shift (Syn.shift V)
        let m₂ := Syn.shift (Syn.shift m)
        let Δ := lt (var 0) (succ m₂) :: lt (var 1) (succ m₂) :: Γ.map (Fm.shift ∘ Fm.shift)
        have hVU₂ : Δ ⊢[PRAAx] matEq (matMul V₂ U₂ m₂ m₂ m₂) (identityMat m₂) m₂ m₂ := by
          simpa only [Δ, U₂, V₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq,
            subst_matMul, subst_identityMat, Syn.shift] using
            (.andE₂ (.andE₂ (.andE₂ hu)) : Γ ⊢[PRAAx] _).shift.shift.wk.wk
        refine .orE (zero_or_succ (var 1)) ?_ ?_
        · refine .orE (zero_or_succ (var 0)) ?_ ?_
          · exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_zero scalarOne (matMul V₂ U₂ m₂ m₂ m₂) m₂ m₂)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_zero_zero scalarOne (identityMat m₂) m₂ m₂)).eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
                lt (pred (var 0)) m₂ :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
            exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_succ scalarOne (matMul V₂ U₂ m₂ m₂ m₂) m₂ m₂ (pred (var 0)) hjpos)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_zero_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 0)) hjpos)).eqSymm)
        · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx] lt (pred (var 1)) m₂ :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp1.wk)
          refine .orE (zero_or_succ (var 0)) ?_ ?_
          · exact rationalEq_of_eq (((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_zero scalarOne (matMul V₂ U₂ m₂ m₂ m₂) m₂ m₂ (pred (var 1)) hipos.wk)).eqTrans
              ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_succ_zero scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) hipos.wk)).eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ) ⊢[PRAAx]
                lt (pred (var 0)) m₂ :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (succ m₂)) Prf.hyp0.wk.wk)
            have hL := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_succ scalarOne (matMul V₂ U₂ m₂ m₂ m₂) m₂ m₂ (pred (var 1)) (pred (var 0))
                hipos.wk hjpos)
            have hR := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_succ_succ scalarOne (identityMat m₂) m₂ m₂ (pred (var 1)) (pred (var 0))
                hipos.wk hjpos)
            exact rationalEq_trans (rationalEq_of_eq hL)
              (rationalEq_trans (matEq_at hVU₂.wk.wk hipos.wk hjpos) (rationalEq_of_eq hR.eqSymm)))
        (extendBlock1_identity m))
  exact .andI hiU (.andI hiV (.andI hUV hVU))

theorem determinant_extendDiag1 (d B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (extendDiag1 d B m m) (succ m))
      (RationalArithmetic.multiply d (determinant B m)) := by
  let E := extendDiag1 d B m m
  let ME := matrix E (succ m) (succ m)
  have hz : Γ ⊢[PRAAx] AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.zeroAfterFirstColumn ME m zero := by
    unfold AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.zeroAfterFirstColumn
    ipra_enter [hj]
    let d₁ := Syn.shift d
    let B₁ := Syn.shift B
    let m₁ := Syn.shift m
    have hjlt : (lt (var 0) m₁ :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
    simpa only [E, ME, d₁, B₁, m₁, Syn.shift, subst_matrix, subst_extendDiag1, subst_cell,
      subst_qzero, PTm.subst_succ] using
      (matrix_lookup (extendDiag1 d₁ B₁ m₁ m₁) (succ m₁) (succ m₁) zero (succ (var 0))
        (Order.lt_succ_of_le (zero_le m₁)) (Order.succ_le_succ hjlt)).eqTrans
        ((embed_congr (extendDiag1_zero_succ d₁ B₁ m₁ m₁ (var 0) hjlt)).eqTrans embed_zero)
  have hblk := AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.scalar_det_first_block ME m hz
  have h00 : Γ ⊢[PRAAx] cell ME zero zero ≐ embed d :=
    (matrix_lookup E (succ m) (succ m) zero zero
      (Order.lt_succ_of_le (zero_le m)) (Order.lt_succ_of_le (zero_le m))).eqTrans
      (embed_congr (extendDiag1_zero_zero d B m m))
  have hcells : Γ ⊢[PRAAx]
      scalarCellsEqual (AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.tailTable ME m)
        (matrix B m m) m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let d₂ := Syn.shift (Syn.shift d)
    let B₂ := Syn.shift (Syn.shift B)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let Ectx := lt (var 0) m₂ :: Δ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hi' : Ectx ⊢[PRAAx] lt (var 1) m₂ := by
      simpa only [Ectx, m₂, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
        (Order.shift_lt hi).wk
    have hj' : Ectx ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have eqv : Ectx ⊢[PRAAx]
        cell (AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.tailTable
          (matrix (extendDiag1 d₂ B₂ m₂ m₂) (succ m₂) (succ m₂)) m₂) (var 1) (var 0) ≐
        cell (matrix B₂ m₂ m₂) (var 1) (var 0) :=
      (AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.tail_lookup
        (matrix (extendDiag1 d₂ B₂ m₂ m₂) (succ m₂) (succ m₂)) m₂ (var 1) (var 0) hi' hj').eqTrans
        ((matrix_lookup (extendDiag1 d₂ B₂ m₂ m₂) (succ m₂) (succ m₂) (succ (var 1)) (succ (var 0))
          (Order.succ_le_succ hi') (Order.succ_le_succ hj')).eqTrans
          ((embed_congr (extendDiag1_succ_succ d₂ B₂ m₂ m₂ (var 1) (var 0) hi' hj')).eqTrans
            (matrix_lookup B₂ m₂ m₂ (var 1) (var 0) hi' hj').eqSymm))
    simpa only [Ectx, Δ, List.map_cons, E, ME, d₂, B₂, m₂, Syn.shift, PTm.subst_succ,
      AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant.subst_tailTable, subst_matrix,
      subst_extendDiag1, subst_cell, Fin.succ_zero_eq_one, Syn.subst_var] using
      GaussianRationalValueEquality.equal_values_of_recode_equal _ _
        (GaussianTranslatedNonconstant.recode_congr eqv)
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
    (cell_congr hB (.eqRefl i) (ipra_monus_congr (.eqRefl j) hP))

theorem hcatMat_left (A B M P Q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] cell (hcatMat A B M P Q) i j ≐ cell A i j :=
  (hcatMat_at A B M P Q i j hi (ipra_lt_add_right Q hj)).eqTrans (condVal_one (isLt_of_lt hj))

theorem hcatMat_right (A B M P Q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hpj : Γ ⊢[PRAAx] le P j) (hj : Γ ⊢[PRAAx] lt j (P + Q)) :
    Γ ⊢[PRAAx] cell (hcatMat A B M P Q) i j ≐ cell B i (monus j P) :=
  (hcatMat_at A B M P Q i j hi hj).eqTrans (condVal_zero (isLt_of_le hpj))

theorem integralRect_hcatMat (p A B M P Q : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A M P) (hB : Γ ⊢[PRAAx] integralRect p B M Q) :
    Γ ⊢[PRAAx] integralRect p (hcatMat A B M P Q) M (P + Q) := by
  refine integralRect_intro p (hcatMat A B M P Q) M (P + Q) ?_
  simp only [Syn.shift, subst_hcatMat, PTm.subst_add]
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let Δ := lt (var 0) (P₂ + Q₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M₂ P₂ := by
    simpa only [Δ, p₂, A₂, M₂, P₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ M₂ Q₂ := by
    simpa only [Δ, p₂, B₂, M₂, Q₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hB.shift.shift.wk.wk
  refine .orE (lt_or_le (var 0) P₂) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (hcatMat_left A₂ B₂ M₂ P₂ Q₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0).eqSymm
      (integralRect_at hA₂.wk Prf.hyp1.wk Prf.hyp0)
  · have hmq : (le P₂ (var 0) :: Δ) ⊢[PRAAx] lt (monus (var 0) P₂) Q₂ :=
      ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk
    exact integral_congr (.eqRefl p₂)
      (hcatMat_right A₂ B₂ M₂ P₂ Q₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk).eqSymm
      (integralRect_at hB₂.wk Prf.hyp1.wk hmq)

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
    (cell_congr hB (ipra_monus_congr (.eqRefl i) hP) (.eqRefl j))

theorem vcatMat_top (A B P Q N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i P) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (vcatMat A B P Q N) i j ≐ cell A i j :=
  (vcatMat_at A B P Q N i j (ipra_lt_add_right Q hi) hj).eqTrans (condVal_one (isLt_of_lt hi))

theorem vcatMat_bot (A B P Q N i j : PTm n)
    (hpi : Γ ⊢[PRAAx] le P i) (hi : Γ ⊢[PRAAx] lt i (P + Q)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (vcatMat A B P Q N) i j ≐ cell B (monus i P) j :=
  (vcatMat_at A B P Q N i j hi hj).eqTrans (condVal_zero (isLt_of_le hpi))

theorem integralRect_vcatMat (p A B P Q N : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A P N) (hB : Γ ⊢[PRAAx] integralRect p B Q N) :
    Γ ⊢[PRAAx] integralRect p (vcatMat A B P Q N) (P + Q) N := by
  refine integralRect_intro p (vcatMat A B P Q N) (P + Q) N ?_
  simp only [Syn.shift, subst_vcatMat, PTm.subst_add]
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) (P₂ + Q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ P₂ N₂ := by
    simpa only [Δ, p₂, A₂, P₂, N₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ Q₂ N₂ := by
    simpa only [Δ, p₂, B₂, Q₂, N₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hB.shift.shift.wk.wk
  refine .orE (lt_or_le (var 1) P₂) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (vcatMat_top A₂ B₂ P₂ Q₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk).eqSymm
      (integralRect_at hA₂.wk Prf.hyp0 Prf.hyp0.wk)
  · have hmp : (le P₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 1) P₂) Q₂ :=
      ipra_add_monus_lt Prf.hyp0 Prf.hyp1.wk
    exact integral_congr (.eqRefl p₂)
      (vcatMat_bot A₂ B₂ P₂ Q₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk Prf.hyp0.wk).eqSymm
      (integralRect_at hB₂.wk hmp Prf.hyp0.wk)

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
      (cell_congr hB (ipra_monus_congr (.eqRefl i) hp) (ipra_monus_congr (.eqRefl j) hp)))

theorem blockDiagMat_tl (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ cell A i j :=
  (blockDiagMat_at A B p q i j (ipra_lt_add_right q hi) (ipra_lt_add_right q hj)).eqTrans
    ((condVal_one (isLt_of_lt hi)).eqTrans (condVal_one (isLt_of_lt hj)))

theorem blockDiagMat_tr (A B p q i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i p) (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ scalarZero :=
  (blockDiagMat_at A B p q i j (ipra_lt_add_right q hi) hj).eqTrans
    ((condVal_one (isLt_of_lt hi)).eqTrans (condVal_zero (isLt_of_le hpj)))

theorem blockDiagMat_bl (A B p q i j : PTm n)
    (hpi : Γ ⊢[PRAAx] le p i) (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockDiagMat A B p q) i j ≐ scalarZero :=
  (blockDiagMat_at A B p q i j hi (ipra_lt_add_right q hj)).eqTrans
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
  (blockDiagMat_br A B p q (p + i) (p + j) (ipra_le_add_right p i) (ipra_add_lt_add_left p hi)
    (ipra_le_add_right p j) (ipra_add_lt_add_left p hj)).eqTrans
    (cell_congr (.eqRefl B) (ipra_monus_add_left p i) (ipra_monus_add_left p j))

theorem integralRect_blockDiagMat (pr A B p q : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime pr)
    (hA : Γ ⊢[PRAAx] integralRect pr A p p) (hB : Γ ⊢[PRAAx] integralRect pr B q q) :
    Γ ⊢[PRAAx] integralRect pr (blockDiagMat A B p q) (p + q) (p + q) := by
  refine integralRect_intro pr (blockDiagMat A B p q) (p + q) (p + q) ?_
  simp only [Syn.shift, subst_blockDiagMat, PTm.subst_add]
  let pr₂ := Syn.shift (Syn.shift pr)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hpr₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime pr₂ := by
    simpa only [Δ, pr₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect pr₂ A₂ p₂ p₂ := by
    simpa only [Δ, pr₂, A₂, p₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect pr₂ B₂ q₂ q₂ := by
    simpa only [Δ, pr₂, B₂, q₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integralRect, Syn.shift] using hB.shift.shift.wk.wk
  refine .orE (lt_or_le (var 1) p₂) ?_ ?_
  · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
    · exact integral_congr (.eqRefl pr₂)
        (blockDiagMat_tl A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
        (integralRect_at hA₂.wk.wk Prf.hyp1 Prf.hyp0)
    · exact integral_congr (.eqRefl pr₂)
        (blockDiagMat_tr A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0 Prf.hyp0.wk.wk).eqSymm
        (integral_zero pr₂ hpr₂.wk.wk)
  · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
    · exact integral_congr (.eqRefl pr₂)
        (blockDiagMat_bl A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0).eqSymm
        (integral_zero pr₂ hpr₂.wk.wk)
    · have hiq : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 1) p₂) q₂ :=
        ipra_add_monus_lt Prf.hyp1 Prf.hyp1.wk.wk
      have hjq : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 0) p₂) q₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
      exact integral_congr (.eqRefl pr₂)
        (blockDiagMat_br A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp1.wk.wk
          Prf.hyp0 Prf.hyp0.wk.wk).eqSymm
        (integralRect_at hB₂.wk.wk hiq hjq)

theorem blockDiagMat_mul (A B C D p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockDiagMat A B p q) (blockDiagMat C D p q) (p + q) (p + q) (p + q))
      (blockDiagMat (matMul A C p p p) (matMul B D q q q) p q) (p + q) (p + q) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_blockDiagMat, PTm.subst_add]
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let C₂ := Syn.shift (Syn.shift C)
  let D₂ := Syn.shift (Syn.shift D)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  let X := blockDiagMat A₂ B₂ p₂ q₂
  let Y := blockDiagMat C₂ D₂ p₂ q₂
  let Z := blockDiagMat (matMul A₂ C₂ p₂ p₂ p₂) (matMul B₂ D₂ q₂ q₂ q₂) p₂ q₂
  have hi : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := Prf.hyp0
  have splitSum (Δ' : List (Fm PTm (n + 2))) (s1 s2 : PTm (n + 2)) :
      Δ' ⊢[PRAAx] scalarDot s1 s2 (p₂ + q₂) (var 1) (var 0) ≐
        qadd (scalarDot s1 s2 p₂ (var 1) (var 0))
          (sum (addShiftBody scalarBody) q₂ (pairT p₂ (scalarData s1 s2 (var 1) (var 0)))) :=
    qsum_split scalarBody p₂ q₂ (scalarData s1 s2 (var 1) (var 0))
  refine .orE (lt_or_le (var 1) p₂) ?_ ?_
  · let Δ₁ := lt (var 1) p₂ :: Δ
    have hzTail : Δ₁ ⊢[PRAAx] zeroTerms (addShiftBody scalarBody) q₂
        (pairT p₂ (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) := by
      ipra_enter [hk]
      let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
      let p' := Syn.shift p₂; let q' := Syn.shift q₂
      let k : PTm (n + 3) := var 0
      let i' : PTm (n + 3) := var 2
      let j' : PTm (n + 3) := var 1
      let Δ' := lt k q' :: Δ₁.map Fm.shift
      have hi' : Δ' ⊢[PRAAx] lt i' p' := by
        simpa only [Δ', i', p', Fm.shift, subst_lt, Syn.shift, Syn.subst_var,
          Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 1) p₂).shift.wk
      have hX0 : Δ' ⊢[PRAAx]
          cell (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q')) i' (p' + k) ≐ qzero :=
        (matrix_lookup _ (p' + q') (p' + q') i' (p' + k) (ipra_lt_add_right q' hi')
          (ipra_add_lt_add_left p' Prf.hyp0)).eqTrans
          ((embed_congr (blockDiagMat_tr A' B' p' q' i' (p' + k) hi' (ipra_le_add_right p' k)
            (ipra_add_lt_add_left p' Prf.hyp0))).eqTrans embed_zero)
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
    refine .orE (lt_or_le (var 0) p₂) ?_ ?_
    · let Δ₂ := lt (var 0) p₂ :: Δ₁
      have hdot : Δ₂ ⊢[PRAAx] scalarDot (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) p₂ (var 1) (var 0) ≐
          scalarDot (matrix A₂ p₂ p₂) (matrix C₂ p₂ p₂) p₂ (var 1) (var 0) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody p₂ _ _ ?_
        ipra_enter [hk]
        let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
        let p' := Syn.shift p₂; let q' := Syn.shift q₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k p' :: Δ₂.map Fm.shift
        have hi' : Δ' ⊢[PRAAx] lt i' p' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, i', p', Fm.shift, subst_lt, Syn.shift,
            Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 1) p₂).shift.wk.wk
        have hj' : Δ' ⊢[PRAAx] lt j' p' := by
          simpa only [Δ', Δ₂, List.map_cons, j', p', Fm.shift, subst_lt, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] lt (var 0) p₂).shift.wk
        have hX := (matrix_lookup (blockDiagMat A' B' p' q') (p' + q') (p' + q') i' k
          (ipra_lt_add_right q' hi') (ipra_lt_add_right q' Prf.hyp0)).eqTrans
          ((embed_congr (blockDiagMat_tl A' B' p' q' i' k hi' Prf.hyp0)).eqTrans
            (matrix_lookup A' p' p' i' k hi' Prf.hyp0).eqSymm)
        have hY := (matrix_lookup (blockDiagMat C' D' p' q') (p' + q') (p' + q') k j'
          (ipra_lt_add_right q' Prf.hyp0) (ipra_lt_add_right q' hj')).eqTrans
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
    · let Δ₂ := le p₂ (var 0) :: Δ₁
      have hzHead : Δ₂ ⊢[PRAAx] zeroTerms scalarBody p₂
          (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
            (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0)) := by
        ipra_enter [hk]
        let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
        let p' := Syn.shift p₂; let q' := Syn.shift q₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k p' :: Δ₂.map Fm.shift
        have hpj' : Δ' ⊢[PRAAx] le p' j' := by
          simpa only [Δ', Δ₂, List.map_cons, p', j', Fm.shift, subst_le, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] le p₂ (var 0)).shift.wk
        have hjlt' : Δ' ⊢[PRAAx] lt j' (p' + q') := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, p', q', j', Fm.shift, subst_lt, PTm.subst_add,
            Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using hj.shift.wk.wk.wk
        have hY0 : Δ' ⊢[PRAAx]
            cell (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) k j' ≐ qzero :=
          (matrix_lookup _ (p' + q') (p' + q') k j' (ipra_lt_add_right q' Prf.hyp0) hjlt').eqTrans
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
  · let Δ₁ := le p₂ (var 1) :: Δ
    have hzHead : Δ₁ ⊢[PRAAx] zeroTerms scalarBody p₂
        (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
          (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0)) := by
      ipra_enter [hk]
      let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
      let p' := Syn.shift p₂; let q' := Syn.shift q₂
      let k : PTm (n + 3) := var 0
      let i' : PTm (n + 3) := var 2
      let j' : PTm (n + 3) := var 1
      let Δ' := lt k p' :: Δ₁.map Fm.shift
      have hpi' : Δ' ⊢[PRAAx] le p' i' := by
        simpa only [Δ', Δ₁, List.map_cons, p', i', Fm.shift, subst_le, Syn.shift,
          Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] le p₂ (var 1)).shift.wk
      have hilt' : Δ' ⊢[PRAAx] lt i' (p' + q') := by
        simpa only [Δ', Δ₁, List.map_cons, p', q', i', Fm.shift, subst_lt, PTm.subst_add,
          Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using hi.shift.wk.wk
      have hX0 : Δ' ⊢[PRAAx]
          cell (matrix (blockDiagMat A' B' p' q') (p' + q') (p' + q')) i' k ≐ qzero :=
        (matrix_lookup _ (p' + q') (p' + q') i' k hilt' (ipra_lt_add_right q' Prf.hyp0)).eqTrans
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
    refine .orE (lt_or_le (var 0) p₂) ?_ ?_
    · let Δ₂ := lt (var 0) p₂ :: Δ₁
      have hzTail : Δ₂ ⊢[PRAAx] zeroTerms (addShiftBody scalarBody) q₂
          (pairT p₂ (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
            (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) := by
        ipra_enter [hk]
        let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
        let p' := Syn.shift p₂; let q' := Syn.shift q₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k q' :: Δ₂.map Fm.shift
        have hj' : Δ' ⊢[PRAAx] lt j' p' := by
          simpa only [Δ', Δ₂, List.map_cons, j', p', Fm.shift, subst_lt, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] lt (var 0) p₂).shift.wk
        have hY0 : Δ' ⊢[PRAAx]
            cell (matrix (blockDiagMat C' D' p' q') (p' + q') (p' + q')) (p' + k) j' ≐ qzero :=
          (matrix_lookup _ (p' + q') (p' + q') (p' + k) j' (ipra_add_lt_add_left p' Prf.hyp0)
            (ipra_lt_add_right q' hj')).eqTrans
            ((embed_congr (blockDiagMat_bl C' D' p' q' (p' + k) j' (ipra_le_add_right p' k)
              (ipra_add_lt_add_left p' Prf.hyp0) hj')).eqTrans embed_zero)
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
    · let Δ₂ := le p₂ (var 0) :: Δ₁
      have hiq : Δ₂ ⊢[PRAAx] lt (monus (var 1) p₂) q₂ := ipra_add_monus_lt Prf.hyp1 hi.wk.wk
      have hjq : Δ₂ ⊢[PRAAx] lt (monus (var 0) p₂) q₂ := ipra_add_monus_lt Prf.hyp0 hj.wk.wk
      have hdot : Δ₂ ⊢[PRAAx]
          sum (addShiftBody scalarBody) q₂ (pairT p₂
            (scalarData (matrix X (p₂ + q₂) (p₂ + q₂))
              (matrix Y (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))) ≐
          scalarDot (matrix B₂ q₂ q₂) (matrix D₂ q₂ q₂) q₂ (monus (var 1) p₂) (monus (var 0) p₂) := by
        unfold scalarDot
        refine GaussianRationalFiniteSum.sum_congr_bounded (addShiftBody scalarBody) scalarBody q₂ _ _ ?_
        ipra_enter [hk]
        let A' := Syn.shift A₂; let B' := Syn.shift B₂; let C' := Syn.shift C₂; let D' := Syn.shift D₂
        let p' := Syn.shift p₂; let q' := Syn.shift q₂
        let k : PTm (n + 3) := var 0
        let i' : PTm (n + 3) := var 2
        let j' : PTm (n + 3) := var 1
        let Δ' := lt k q' :: Δ₂.map Fm.shift
        have hpi' : Δ' ⊢[PRAAx] le p' i' := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, p', i', Fm.shift, subst_le, Syn.shift,
            Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp0 : Δ₁ ⊢[PRAAx] le p₂ (var 1)).shift.wk.wk
        have hpj' : Δ' ⊢[PRAAx] le p' j' := by
          simpa only [Δ', Δ₂, List.map_cons, p', j', Fm.shift, subst_le, Syn.shift,
            Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ₂ ⊢[PRAAx] le p₂ (var 0)).shift.wk
        have hilt' : Δ' ⊢[PRAAx] lt i' (p' + q') := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, p', q', i', Fm.shift, subst_lt, PTm.subst_add,
            Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using hi.shift.wk.wk.wk
        have hjlt' : Δ' ⊢[PRAAx] lt j' (p' + q') := by
          simpa only [Δ', Δ₂, Δ₁, List.map_cons, p', q', j', Fm.shift, subst_lt, PTm.subst_add,
            Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using hj.shift.wk.wk.wk
        have hiq' : Δ' ⊢[PRAAx] lt (monus i' p') q' := ipra_add_monus_lt hpi' hilt'
        have hjq' : Δ' ⊢[PRAAx] lt (monus j' p') q' := ipra_add_monus_lt hpj' hjlt'
        have hX := (matrix_lookup (blockDiagMat A' B' p' q') (p' + q') (p' + q') i' (p' + k)
          hilt' (ipra_add_lt_add_left p' Prf.hyp0)).eqTrans
          ((embed_congr ((blockDiagMat_br A' B' p' q' i' (p' + k) hpi' hilt'
            (ipra_le_add_right p' k) (ipra_add_lt_add_left p' Prf.hyp0)).eqTrans
            (cell_congr (.eqRefl B') (.eqRefl (monus i' p')) (ipra_monus_add_left p' k)))).eqTrans
            (matrix_lookup B' q' q' (monus i' p') k hiq' Prf.hyp0).eqSymm)
        have hY := (matrix_lookup (blockDiagMat C' D' p' q') (p' + q') (p' + q') (p' + k) j'
          (ipra_add_lt_add_left p' Prf.hyp0) hjlt').eqTrans
          ((embed_congr ((blockDiagMat_br C' D' p' q' (p' + k) j'
            (ipra_le_add_right p' k) (ipra_add_lt_add_left p' Prf.hyp0) hpj' hjlt').eqTrans
            (cell_congr (.eqRefl D') (ipra_monus_add_left p' k) (.eqRefl (monus j' p'))))).eqTrans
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

private def blockDiagIdLeftInv (B q p : PTm n) : Fm PTm n :=
  embed (determinant (blockDiagMat (identityMat p) B p q) (p + q)) ≐ embed (determinant B q)

ipra_subst blockDiagIdLeftInv [subst_embed, subst_determinant, subst_blockDiagMat, subst_identityMat,
  PTm.subst_add]

theorem determinant_blockDiag_id_left (B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat (identityMat p) B p q) (p + q))
      (determinant B q) := by
  let B' := Syn.shift B
  let q' := Syn.shift q
  have all : Γ ⊢[PRAAx] .all (blockDiagIdLeftInv B' q' (var 0)) := by
    ipra_qfind (True.intro) [B', q', subst_blockDiagIdLeftInv]
    · have hm0 : Γ ⊢[PRAAx] matEq (blockDiagMat (identityMat zero) B zero q) B q q := by
        refine matEq_intro _ _ _ _ ?_
        simp only [Syn.shift, subst_blockDiagMat, subst_identityMat, ConciseIPRA.PTm.subst_zero]
        let B₂ := Syn.shift (Syn.shift B)
        let q₂ := Syn.shift (Syn.shift q)
        let Δ := lt (var 0) q₂ :: lt (var 1) q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
        have hBR : Δ ⊢[PRAAx] cell (blockDiagMat (identityMat zero) B₂ zero q₂) (var 1) (var 0) ≐
            cell B₂ (monus (var 1) zero) (monus (var 0) zero) :=
          blockDiagMat_br (identityMat zero) B₂ zero q₂ (var 1) (var 0)
            (zero_le (var 1)) (lt_congr (.eqRefl _) (ipra_zero_add q₂).eqSymm Prf.hyp1)
            (zero_le (var 0)) (lt_congr (.eqRefl _) (ipra_zero_add q₂).eqSymm Prf.hyp0)
        have hM := hBR.eqTrans (cell_congr (.eqRefl B₂) (ipra_monus_zero (var 1)) (ipra_monus_zero (var 0)))
        exact rationalEq_of_eq hM
      have hDet := rationalEq_trans
        (rationalEq_of_eq (determinant_congr (.eqRefl _) (ipra_zero_add q)))
        (determinant_congr_matEq (blockDiagMat (identityMat zero) B zero q) B q hm0)
      exact embed_equal _ _ hDet
    · let Δ := blockDiagIdLeftInv B' q' (var 0) :: Γ.map Fm.shift
      have hmStep : Δ ⊢[PRAAx] matEq (blockDiagMat (identityMat (succ (var 0))) B' (succ (var 0)) q')
          (extendBlock1 (blockDiagMat (identityMat (var 0)) B' (var 0) q') ((var 0) + q'))
          (succ ((var 0) + q')) (succ ((var 0) + q')) := by
        refine matEq_intro _ _ _ _ ?_
        simp only [Syn.shift, subst_blockDiagMat, subst_identityMat, subst_extendBlock1,
          PTm.subst_add, PTm.subst_succ]
        let p₃ := Syn.shift (Syn.shift (var 0 : PTm (n + 1)))
        let B₃ := Syn.shift (Syn.shift B')
        let q₃ := Syn.shift (Syn.shift q')
        let Δ₂ := lt (var 0) (succ (p₃ + q₃)) :: lt (var 1) (succ (p₃ + q₃)) :: Δ.map (Fm.shift ∘ Fm.shift)
        have hiS : Δ₂ ⊢[PRAAx] lt (var 1) (succ p₃ + q₃) :=
          lt_congr (.eqRefl (var 1)) (succ_add p₃ q₃).eqSymm Prf.hyp1
        have hjS : Δ₂ ⊢[PRAAx] lt (var 0) (succ p₃ + q₃) :=
          lt_congr (.eqRefl (var 0)) (succ_add p₃ q₃).eqSymm Prf.hyp0
        have hi' : Δ₂ ⊢[PRAAx] lt (var 1) (succ (p₃ + q₃)) := Prf.hyp1
        have hj' : Δ₂ ⊢[PRAAx] lt (var 0) (succ (p₃ + q₃)) := Prf.hyp0
        refine .orE (zero_or_succ (var 1)) ?_ ?_
        · refine .orE (zero_or_succ (var 0)) ?_ ?_
          · have hL : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ₂) ⊢[PRAAx]
                cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐ scalarOne :=
              (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                ((blockDiagMat_tl (identityMat (succ p₃)) B₃ (succ p₃) q₃ zero zero
                  (Order.lt_succ_of_le (zero_le p₃)) (Order.lt_succ_of_le (zero_le p₃))).eqTrans
                  (identityMat_diag (succ p₃) zero zero
                    (Order.lt_succ_of_le (zero_le p₃)) (Order.lt_succ_of_le (zero_le p₃)) (.eqRefl zero)))
            have hR : ((var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ₂) ⊢[PRAAx]
                cell (extendDiag1 scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃)) (var 1) (var 0) ≐ scalarOne :=
              (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_zero_zero scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃))
            exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ₂) ⊢[PRAAx]
                lt (pred (var 0)) (p₃ + q₃) :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl _) hj'.wk.wk)
            have hR := (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
              (extendDiag1_zero_succ scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                (p₃ + q₃) (p₃ + q₃) (pred (var 0)) hjpos)
            have hL : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ₂) ⊢[PRAAx]
                cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐ scalarZero := by
              refine .orE (lt_or_le (var 0) (succ p₃)) ?_ ?_
              · have hne : (lt (var 0) (succ p₃) :: (var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ zero) :: Δ₂) ⊢[PRAAx]
                    neg (var 1 ≐ var 0) :=
                  .impI (succ_ne_zero (Prf.hyp1.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans Prf.hyp1.wk.wk)))
                exact (blockDiagMat_tl (identityMat (succ p₃)) B₃ (succ p₃) q₃ (var 1) (var 0)
                  (lt_congr Prf.hyp1.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃))) Prf.hyp0).eqTrans
                  (identityMat_off (succ p₃) (var 1) (var 0)
                    (lt_congr Prf.hyp1.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃))) Prf.hyp0 hne)
              · exact blockDiagMat_tr (identityMat (succ p₃)) B₃ (succ p₃) q₃ (var 1) (var 0)
                  (lt_congr Prf.hyp1.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃)))
                  Prf.hyp0 hjS.wk.wk.wk
            exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
        · have hipos : ((var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx] lt (pred (var 1)) (p₃ + q₃) :=
            Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl _) hi'.wk)
          refine .orE (zero_or_succ (var 0)) ?_ ?_
          · have hR : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx]
                cell (extendDiag1 scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃)) (var 1) (var 0) ≐ scalarZero :=
              (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_succ_zero scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃) (pred (var 1)) hipos.wk)
            have hL : ((var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx]
                cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐ scalarZero := by
              refine .orE (lt_or_le (var 1) (succ p₃)) ?_ ?_
              · have hne : (lt (var 1) (succ p₃) :: (var 0 ≐ zero) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx]
                    neg (var 1 ≐ var 0) :=
                  .impI (succ_ne_zero (Prf.hyp1.wk.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans Prf.hyp1.wk)))
                exact (blockDiagMat_tl (identityMat (succ p₃)) B₃ (succ p₃) q₃ (var 1) (var 0)
                  Prf.hyp0 (lt_congr Prf.hyp0.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃)))).eqTrans
                  (identityMat_off (succ p₃) (var 1) (var 0) Prf.hyp0
                    (lt_congr Prf.hyp0.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃))) hne)
              · exact blockDiagMat_bl (identityMat (succ p₃)) B₃ (succ p₃) q₃ (var 1) (var 0)
                  Prf.hyp0 hiS.wk.wk.wk (lt_congr Prf.hyp0.wk.eqSymm (.eqRefl _) (Order.lt_succ_of_le (zero_le p₃)))
            exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
          · have hjpos : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx]
                lt (pred (var 0)) (p₃ + q₃) :=
              Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl _) hj'.wk.wk)
            have hR : ((var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂) ⊢[PRAAx]
                cell (extendDiag1 scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃)) (var 1) (var 0) ≐
                cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) (pred (var 1)) (pred (var 0)) :=
              (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
                (extendDiag1_succ_succ scalarOne (blockDiagMat (identityMat p₃) B₃ p₃ q₃)
                  (p₃ + q₃) (p₃ + q₃) (pred (var 1)) (pred (var 0)) hipos.wk hjpos)
            let Δ₂' := (var 0 ≐ (pred (var 0)).succ) :: (var 1 ≐ (pred (var 1)).succ) :: Δ₂
            have hL : Δ₂' ⊢[PRAAx]
                cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐
                cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) (pred (var 1)) (pred (var 0)) := by
              let i0 := pred (var 1 : PTm (n + 3))
              let j0 := pred (var 0 : PTm (n + 3))
              have hiEq : Δ₂' ⊢[PRAAx] var 1 ≐ succ i0 := Prf.hyp1
              have hjEq : Δ₂' ⊢[PRAAx] var 0 ≐ succ j0 := Prf.hyp0
              refine .orE (lt_or_le i0 p₃) ?_ ?_
              · refine .orE (lt_or_le j0 p₃) ?_ ?_
                · let Δ₃ := lt j0 p₃ :: lt i0 p₃ :: Δ₂'
                  have hLtl : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐
                      cell (identityMat (succ p₃)) (succ i0) (succ j0) :=
                    (cell_congr (.eqRefl _) hiEq.wk.wk hjEq.wk.wk).eqTrans
                      (blockDiagMat_tl (identityMat (succ p₃)) B₃ (succ p₃) q₃ (succ i0) (succ j0)
                        (Order.succ_le_succ Prf.hyp1) (Order.succ_le_succ Prf.hyp0))
                  have hRtl : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) i0 j0 ≐ cell (identityMat p₃) i0 j0 :=
                    blockDiagMat_tl (identityMat p₃) B₃ p₃ q₃ i0 j0 Prf.hyp1 Prf.hyp0
                  have hI1 : Δ₃ ⊢[PRAAx] cell (identityMat (succ p₃)) (succ i0) (succ j0) ≐
                      condVal (isEq (succ i0) (succ j0)) scalarOne scalarZero :=
                    identityMat_at (succ p₃) (succ i0) (succ j0)
                      (Order.succ_le_succ Prf.hyp1) (Order.succ_le_succ Prf.hyp0)
                  have hI0 : Δ₃ ⊢[PRAAx] cell (identityMat p₃) i0 j0 ≐
                      condVal (isEq i0 j0) scalarOne scalarZero :=
                    identityMat_at p₃ i0 j0 Prf.hyp1 Prf.hyp0
                  refine .orE (eq_or_ne i0 j0) ?_ ?_
                  · have hS : ((i0 ≐ j0) :: Δ₃) ⊢[PRAAx]
                        cell (identityMat (succ p₃)) (succ i0) (succ j0) ≐ cell (identityMat p₃) i0 j0 :=
                      (hI1.wk.eqTrans (condVal_one (isEq_of_eq (congrSucc Prf.hyp0)))).eqTrans
                        (hI0.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqSymm
                    exact hLtl.wk.eqTrans (hS.eqTrans hRtl.wk.eqSymm)
                  · have hneS : (neg (i0 ≐ j0) :: Δ₃) ⊢[PRAAx]
                        neg (succ i0 ≐ succ j0) := .impI (.impE Prf.hyp0.wk (succ_inj Prf.hyp0))
                    have hS : (neg (i0 ≐ j0) :: Δ₃) ⊢[PRAAx]
                        cell (identityMat (succ p₃)) (succ i0) (succ j0) ≐ cell (identityMat p₃) i0 j0 :=
                      (hI1.wk.eqTrans (condVal_zero (isEq_of_ne hneS))).eqTrans
                        (hI0.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqSymm
                    exact hLtl.wk.eqTrans (hS.eqTrans hRtl.wk.eqSymm)
                · let Δ₃ := le p₃ j0 :: lt i0 p₃ :: Δ₂'
                  have hj_lt : Δ₃ ⊢[PRAAx] lt (succ j0) (succ p₃ + q₃) :=
                    lt_congr hjEq.wk.wk (.eqRefl _) hjS.wk.wk.wk.wk
                  have hLtr : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐ scalarZero :=
                    (cell_congr (.eqRefl _) hiEq.wk.wk hjEq.wk.wk).eqTrans
                      (blockDiagMat_tr (identityMat (succ p₃)) B₃ (succ p₃) q₃ (succ i0) (succ j0)
                        (Order.succ_le_succ Prf.hyp1) (Order.succ_le_succ Prf.hyp0) hj_lt)
                  have hRtr : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) i0 j0 ≐ scalarZero :=
                    blockDiagMat_tr (identityMat p₃) B₃ p₃ q₃ i0 j0 Prf.hyp1 Prf.hyp0 hjpos.wk.wk
                  exact hLtr.eqTrans hRtr.eqSymm
              · refine .orE (lt_or_le j0 p₃) ?_ ?_
                · let Δ₃ := lt j0 p₃ :: le p₃ i0 :: Δ₂'
                  have hi_lt : Δ₃ ⊢[PRAAx] lt (succ i0) (succ p₃ + q₃) :=
                    lt_congr hiEq.wk.wk (.eqRefl _) hiS.wk.wk.wk.wk
                  have hLbl : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐ scalarZero :=
                    (cell_congr (.eqRefl _) hiEq.wk.wk hjEq.wk.wk).eqTrans
                      (blockDiagMat_bl (identityMat (succ p₃)) B₃ (succ p₃) q₃ (succ i0) (succ j0)
                        (Order.succ_le_succ Prf.hyp1) hi_lt (Order.succ_le_succ Prf.hyp0))
                  have hRbl : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) i0 j0 ≐ scalarZero :=
                    blockDiagMat_bl (identityMat p₃) B₃ p₃ q₃ i0 j0 Prf.hyp1 hipos.wk.wk.wk Prf.hyp0
                  exact hLbl.eqTrans hRbl.eqSymm
                · let Δ₃ := le p₃ j0 :: le p₃ i0 :: Δ₂'
                  have hi_lt : Δ₃ ⊢[PRAAx] lt (succ i0) (succ p₃ + q₃) :=
                    lt_congr hiEq.wk.wk (.eqRefl _) hiS.wk.wk.wk.wk
                  have hj_lt : Δ₃ ⊢[PRAAx] lt (succ j0) (succ p₃ + q₃) :=
                    lt_congr hjEq.wk.wk (.eqRefl _) hjS.wk.wk.wk.wk
                  have hLbr : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat (succ p₃)) B₃ (succ p₃) q₃) (var 1) (var 0) ≐
                      cell B₃ (monus (succ i0) (succ p₃)) (monus (succ j0) (succ p₃)) :=
                    (cell_congr (.eqRefl _) hiEq.wk.wk hjEq.wk.wk).eqTrans
                      (blockDiagMat_br (identityMat (succ p₃)) B₃ (succ p₃) q₃ (succ i0) (succ j0)
                        (Order.succ_le_succ Prf.hyp1) hi_lt (Order.succ_le_succ Prf.hyp0) hj_lt)
                  have hRbr : Δ₃ ⊢[PRAAx]
                      cell (blockDiagMat (identityMat p₃) B₃ p₃ q₃) i0 j0 ≐
                      cell B₃ (monus i0 p₃) (monus j0 p₃) :=
                    blockDiagMat_br (identityMat p₃) B₃ p₃ q₃ i0 j0
                      Prf.hyp1 hipos.wk.wk.wk Prf.hyp0 hjpos.wk.wk
                  have hMono : Δ₃ ⊢[PRAAx]
                      cell B₃ (monus (succ i0) (succ p₃)) (monus (succ j0) (succ p₃)) ≐
                      cell B₃ (monus i0 p₃) (monus j0 p₃) :=
                    cell_congr (.eqRefl B₃) (succ_monus_succ i0 p₃) (succ_monus_succ j0 p₃)
                  exact hLbr.eqTrans (hMono.eqTrans hRbr.eqSymm)
            exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
      have hDet := rationalEq_trans
        (rationalEq_of_eq (determinant_congr (.eqRefl _) (succ_add (var 0) q')))
        (rationalEq_trans (determinant_congr_matEq _ _ (succ ((var 0) + q')) hmStep)
          (determinant_extendBlock1 (blockDiagMat (identityMat (var 0)) B' (var 0) q') ((var 0) + q')))
      exact (embed_equal _ _ hDet).eqTrans Prf.hyp0
  have hInst : Γ ⊢[PRAAx]
      embed (determinant (blockDiagMat (identityMat p) B p q) (p + q)) ≐ embed (determinant B q) := by
    simpa only [B', q', blockDiagIdLeftInv, Fm.subst_eq, subst_blockDiagIdLeftInv, subst_embed,
      subst_determinant, subst_blockDiagMat, subst_identityMat, PTm.subst_add, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using all.allE p
  exact (embed_eq_iff _ _).iffMp hInst

/-! ### Shift Permutation Matrix (`shiftPermMat p q`) -/

def shiftPermIdx (p q r : PTm n) : PTm n := condVal (isLt r q) (p + r) (monus r q)

ipra_subst shiftPermIdx [subst_condVal, subst_isLt, PTm.subst_add, PTm.subst_monus]

theorem shiftPermIdx_congr {p p' q q' r r' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] shiftPermIdx p q r ≐ shiftPermIdx p' q' r' :=
  condVal_congr (isLt_congr hr hq) (congrAdd hp hr) (ipra_monus_congr hr hq)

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
      (ipra_add_lt_add_left p Prf.hyp0)
  · have hm := ipra_add_monus_lt Prf.hyp0 (lt_congr (.eqRefl r) (ipra_add_comm p q) hr.wk)
    exact lt_congr (shiftPermIdx_ge p q r Prf.hyp0).eqSymm (.eqRefl (p + q))
      (ipra_lt_add_right q hm)

theorem shiftPermIdx_invol (p q r : PTm n) (hr : Γ ⊢[PRAAx] lt r (p + q)) :
    Γ ⊢[PRAAx] shiftPermIdx q p (shiftPermIdx p q r) ≐ r := by
  refine .orE (lt_or_le r q) ?_ ?_
  · have hs : (lt r q :: Γ) ⊢[PRAAx] shiftPermIdx p q r ≐ p + r := shiftPermIdx_lt p q r Prf.hyp0
    have hl : (lt r q :: Γ) ⊢[PRAAx] le p (shiftPermIdx p q r) :=
      le_congr (.eqRefl p) hs.eqSymm (ipra_le_add_right p r)
    exact (shiftPermIdx_ge q p (shiftPermIdx p q r) hl).eqTrans
      ((ipra_monus_congr hs (.eqRefl p)).eqTrans (ipra_monus_add_left p r))
  · have hs : (le q r :: Γ) ⊢[PRAAx] shiftPermIdx p q r ≐ monus r q := shiftPermIdx_ge p q r Prf.hyp0
    have hm := ipra_add_monus_lt Prf.hyp0 (lt_congr (.eqRefl r) (ipra_add_comm p q) hr.wk)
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
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let p₁ := Syn.shift p
    let q₁ := Syn.shift q
    let N₁ := Syn.shift N
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ Syn.shift c) :: lt k (p₁ + q₁) :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ (p₁ + q₁) := by
      simpa only [Δ, i₁, p₁, q₁, Fm.shift, subst_lt, PTm.subst_add, Syn.shift] using hi.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (shiftPermIdx p₁ q₁ i₁ ≐ k) := by
      have hs : Δ ⊢[PRAAx] Syn.shift c ≐ shiftPermIdx p₁ q₁ i₁ := by
        simpa only [c, p₁, q₁, i₁, Syn.shift, subst_shiftPermIdx] using
          (Prf.eqRefl (shiftPermIdx p₁ q₁ i₁) : Δ ⊢[PRAAx] shiftPermIdx p₁ q₁ i₁ ≐ shiftPermIdx p₁ q₁ i₁)
      exact .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ Syn.shift c)).wk
        (Prf.hyp0.eqSymm.eqTrans hs.wk.eqSymm))
    have hP : Δ ⊢[PRAAx] cell (matrix (shiftPermMat p₁ q₁) (p₁ + q₁) (p₁ + q₁)) i₁ k ≐ qzero :=
      (matrix_lookup (shiftPermMat p₁ q₁) (p₁ + q₁) (p₁ + q₁) i₁ k hi₁ Prf.hyp1).eqTrans
        ((embed_congr ((shiftPermMat_at p₁ q₁ i₁ k hi₁ Prf.hyp1).eqTrans
          (condVal_zero (isEq_of_ne hne)))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (shiftPermMat p₁ q₁) (p₁ + q₁) (p₁ + q₁))
      (matrix A₁ (p₁ + q₁) N₁) i₁ j₁ k
    simpa only [Δ, A₁, p₁, q₁, N₁, i₁, j₁, k, Syn.shift, PTm.subst_add] using
      hbody.eqTrans ((qmul_congr hP (.eqRefl _)).eqTrans (qmul_zero_left _))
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
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let p₁ := Syn.shift p
    let q₁ := Syn.shift q
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ Syn.shift c) :: lt k (p₁ + q₁) :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ (p₁ + q₁) := by
      simpa only [Δ, j₁, p₁, q₁, Fm.shift, subst_lt, PTm.subst_add, Syn.shift] using hj.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (k ≐ shiftPermIdx p₁ q₁ j₁) := by
      have hs : Δ ⊢[PRAAx] Syn.shift c ≐ shiftPermIdx p₁ q₁ j₁ := by
        simpa only [c, p₁, q₁, j₁, Syn.shift, subst_shiftPermIdx] using
          (Prf.eqRefl (shiftPermIdx p₁ q₁ j₁) : Δ ⊢[PRAAx] shiftPermIdx p₁ q₁ j₁ ≐ shiftPermIdx p₁ q₁ j₁)
      exact .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ Syn.shift c)).wk (Prf.hyp0.eqTrans hs.wk.eqSymm))
    have hQ : Δ ⊢[PRAAx] cell (matrix (shiftPermInvMat p₁ q₁) (p₁ + q₁) (p₁ + q₁)) k j₁ ≐ qzero :=
      (matrix_lookup (shiftPermInvMat p₁ q₁) (p₁ + q₁) (p₁ + q₁) k j₁ Prf.hyp1 hj₁).eqTrans
        ((embed_congr ((shiftPermInvMat_at p₁ q₁ k j₁ Prf.hyp1 hj₁).eqTrans
          (condVal_zero (isEq_of_ne hne)))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ (p₁ + q₁))
      (matrix (shiftPermInvMat p₁ q₁) (p₁ + q₁) (p₁ + q₁)) i₁ j₁ k
    simpa only [Δ, A₁, M₁, p₁, q₁, i₁, j₁, k, Syn.shift, PTm.subst_add] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hQ).eqTrans (qmul_zero_right _))
  have hsum := qsum_single_term scalarBody (p + q) c
    (scalarData (matrix A M (p + q)) (matrix (shiftPermInvMat p q) (p + q) (p + q)) i j)
    (embed (cell A i c)) hc (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (shiftPermInvMat p q) M (p + q) (p + q) i j hi hj).eqTrans hsum)

theorem shiftPerm_inv (p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (shiftPermMat p q) (shiftPermInvMat p q) (p + q) (p + q) (p + q))
      (identityMat (p + q)) (p + q) (p + q) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_shiftPermMat, subst_shiftPermInvMat, subst_identityMat,
    PTm.subst_add]
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := Prf.hyp0
  have hL := matMul_shiftPerm_left (shiftPermInvMat p₂ q₂) p₂ q₂ (p₂ + q₂) (var 1) (var 0) hi hj
  have hsc : Δ ⊢[PRAAx] lt (shiftPermIdx p₂ q₂ (var 1)) (p₂ + q₂) :=
    shiftPermIdx_lt_bound p₂ q₂ (var 1) hi
  have hInv := shiftPermInvMat_at p₂ q₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0) hsc hj
  have hId := identityMat_at (p₂ + q₂) (var 1) (var 0) hi hj
  have hEq : Δ ⊢[PRAAx] cell (shiftPermInvMat p₂ q₂) (shiftPermIdx p₂ q₂ (var 1)) (var 0) ≐
      cell (identityMat (p₂ + q₂)) (var 1) (var 0) := by
    refine .orE (eq_or_ne (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0))) ?_ ?_
    · have hij : ((shiftPermIdx p₂ q₂ (var 1) ≐ shiftPermIdx p₂ q₂ (var 0)) :: Δ) ⊢[PRAAx] var 1 ≐ var 0 :=
        (shiftPermIdx_invol p₂ q₂ (var 1) hi.wk).eqSymm.eqTrans
          ((shiftPermIdx_congr (.eqRefl q₂) (.eqRefl p₂) Prf.hyp0).eqTrans
            (shiftPermIdx_invol p₂ q₂ (var 0) hj.wk))
      exact (hInv.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqTrans
        ((hId.wk.eqTrans (condVal_one (isEq_of_eq hij))).eqSymm)
    · have hne : (neg (shiftPermIdx p₂ q₂ (var 1) ≐ shiftPermIdx p₂ q₂ (var 0)) :: Δ) ⊢[PRAAx]
          neg (var 1 ≐ var 0) :=
        .impI (.impE Prf.hyp0.wk (shiftPermIdx_congr (.eqRefl p₂) (.eqRefl q₂) Prf.hyp0))
      exact (hInv.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqTrans
        ((hId.wk.eqTrans (condVal_zero (isEq_of_ne hne))).eqSymm)
  exact rationalEq_trans hL (rationalEq_of_eq hEq)

theorem determinant_blockDiag_id_right (A p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat A (identityMat q) p q) (p + q))
      (determinant A p) := by
  let M := blockDiagMat A (identityMat q) p q
  let P := shiftPermMat p q
  let Q := shiftPermInvMat p q
  have hConj : Γ ⊢[PRAAx] matEq
      (matMul (matMul P M (p + q) (p + q) (p + q)) Q (p + q) (p + q) (p + q))
      (blockDiagMat (identityMat q) A q p) (p + q) (p + q) := by
    refine matEq_intro _ _ _ _ ?_
    simp only [M, P, Q, Syn.shift, subst_matMul, subst_shiftPermMat, subst_shiftPermInvMat,
      subst_blockDiagMat, subst_identityMat, PTm.subst_add]
    let A₂ := Syn.shift (Syn.shift A)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    let M₂ := blockDiagMat A₂ (identityMat q₂) p₂ q₂
    let P₂ := shiftPermMat p₂ q₂
    let Q₂ := shiftPermInvMat p₂ q₂
    have hi : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := Prf.hyp0
    have hi' : Δ ⊢[PRAAx] lt (var 1) (q₂ + p₂) := lt_congr (.eqRefl _) (ipra_add_comm p₂ q₂) hi
    have hj' : Δ ⊢[PRAAx] lt (var 0) (q₂ + p₂) := lt_congr (.eqRefl _) (ipra_add_comm p₂ q₂) hj
    have hR := matMul_shiftPermInv_right (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) (p₂ + q₂) p₂ q₂
      (var 1) (var 0) hi hj
    have hcj : Δ ⊢[PRAAx] lt (shiftPermIdx p₂ q₂ (var 0)) (p₂ + q₂) :=
      shiftPermIdx_lt_bound p₂ q₂ (var 0) hj
    have hL := matMul_shiftPerm_left M₂ p₂ q₂ (p₂ + q₂) (var 1) (shiftPermIdx p₂ q₂ (var 0)) hi hcj
    have hPair : Δ ⊢[PRAAx] rationalEq
        (cell (matMul (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) Q₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂))
          (var 1) (var 0))
        (cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0))) :=
      rationalEq_trans hR hL
    have hTarget : Δ ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
        cell (blockDiagMat (identityMat q₂) A₂ q₂ p₂) (var 1) (var 0) := by
      refine .orE (lt_or_le (var 1) q₂) ?_ ?_
      · have hs1 : (lt (var 1) q₂ :: Δ) ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ p₂ + var 1 :=
          shiftPermIdx_lt p₂ q₂ (var 1) Prf.hyp0
        have hpi1 : (lt (var 1) q₂ :: Δ) ⊢[PRAAx] lt (p₂ + var 1) (p₂ + q₂) :=
          ipra_add_lt_add_left p₂ Prf.hyp0
        refine .orE (lt_or_le (var 0) q₂) ?_ ?_
        · have hs0 : (lt (var 0) q₂ :: lt (var 1) q₂ :: Δ) ⊢[PRAAx]
              shiftPermIdx p₂ q₂ (var 0) ≐ p₂ + var 0 :=
            shiftPermIdx_lt p₂ q₂ (var 0) Prf.hyp0
          have hpi0 : (lt (var 0) q₂ :: lt (var 1) q₂ :: Δ) ⊢[PRAAx] lt (p₂ + var 0) (p₂ + q₂) :=
            ipra_add_lt_add_left p₂ Prf.hyp0
          have hM := (cell_congr (.eqRefl M₂) hs1.wk hs0).eqTrans
            ((blockDiagMat_br_shift A₂ (identityMat q₂) p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
              (identityMat_at q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
          have hB : (lt (var 0) q₂ :: lt (var 1) q₂ :: Δ) ⊢[PRAAx]
              cell (blockDiagMat (identityMat q₂) A₂ q₂ p₂) (var 1) (var 0) ≐ cell (identityMat q₂) (var 1) (var 0) :=
            blockDiagMat_tl (identityMat q₂) A₂ q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
          have hB' := hB.eqTrans (identityMat_at q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
          exact hM.eqTrans hB'.eqSymm
        · have hs0 : (le q₂ (var 0) :: lt (var 1) q₂ :: Δ) ⊢[PRAAx]
              shiftPermIdx p₂ q₂ (var 0) ≐ monus (var 0) q₂ :=
            shiftPermIdx_ge p₂ q₂ (var 0) Prf.hyp0
          have hm0 : (le q₂ (var 0) :: lt (var 1) q₂ :: Δ) ⊢[PRAAx] lt (monus (var 0) q₂) p₂ :=
            ipra_add_monus_lt Prf.hyp0 hj'.wk.wk
          have hM := (cell_congr (.eqRefl M₂) hs1.wk hs0).eqTrans
            (blockDiagMat_bl A₂ (identityMat q₂) p₂ q₂ (p₂ + var 1) (monus (var 0) q₂)
              (ipra_le_add_right p₂ (var 1)) hpi1.wk hm0)
          have hB : (le q₂ (var 0) :: lt (var 1) q₂ :: Δ) ⊢[PRAAx]
              cell (blockDiagMat (identityMat q₂) A₂ q₂ p₂) (var 1) (var 0) ≐ scalarZero :=
            blockDiagMat_tr (identityMat q₂) A₂ q₂ p₂ (var 1) (var 0)
              Prf.hyp1 Prf.hyp0 hj'.wk.wk
          exact hM.eqTrans hB.eqSymm
      · have hs1 : (le q₂ (var 1) :: Δ) ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ monus (var 1) q₂ :=
          shiftPermIdx_ge p₂ q₂ (var 1) Prf.hyp0
        have hm1 : (le q₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 1) q₂) p₂ :=
          ipra_add_monus_lt Prf.hyp0 hi'.wk
        refine .orE (lt_or_le (var 0) q₂) ?_ ?_
        · have hs0 : (lt (var 0) q₂ :: le q₂ (var 1) :: Δ) ⊢[PRAAx]
              shiftPermIdx p₂ q₂ (var 0) ≐ p₂ + var 0 :=
            shiftPermIdx_lt p₂ q₂ (var 0) Prf.hyp0
          have hpi0 : (lt (var 0) q₂ :: le q₂ (var 1) :: Δ) ⊢[PRAAx] lt (p₂ + var 0) (p₂ + q₂) :=
            ipra_add_lt_add_left p₂ Prf.hyp0
          have hM := (cell_congr (.eqRefl M₂) hs1.wk hs0).eqTrans
            (blockDiagMat_tr A₂ (identityMat q₂) p₂ q₂ (monus (var 1) q₂) (p₂ + var 0)
              hm1.wk (ipra_le_add_right p₂ (var 0)) hpi0)
          have hB : (lt (var 0) q₂ :: le q₂ (var 1) :: Δ) ⊢[PRAAx]
              cell (blockDiagMat (identityMat q₂) A₂ q₂ p₂) (var 1) (var 0) ≐ scalarZero :=
            blockDiagMat_bl (identityMat q₂) A₂ q₂ p₂ (var 1) (var 0)
              Prf.hyp1 hi'.wk.wk Prf.hyp0
          exact hM.eqTrans hB.eqSymm
        · have hs0 : (le q₂ (var 0) :: le q₂ (var 1) :: Δ) ⊢[PRAAx]
              shiftPermIdx p₂ q₂ (var 0) ≐ monus (var 0) q₂ :=
            shiftPermIdx_ge p₂ q₂ (var 0) Prf.hyp0
          have hm0 : (le q₂ (var 0) :: le q₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 0) q₂) p₂ :=
            ipra_add_monus_lt Prf.hyp0 hj'.wk.wk
          have hM := (cell_congr (.eqRefl M₂) hs1.wk hs0).eqTrans
            (blockDiagMat_tl A₂ (identityMat q₂) p₂ q₂ (monus (var 1) q₂) (monus (var 0) q₂) hm1.wk hm0)
          have hB : (le q₂ (var 0) :: le q₂ (var 1) :: Δ) ⊢[PRAAx]
              cell (blockDiagMat (identityMat q₂) A₂ q₂ p₂) (var 1) (var 0) ≐
              cell A₂ (monus (var 1) q₂) (monus (var 0) q₂) :=
            blockDiagMat_br (identityMat q₂) A₂ q₂ p₂ (var 1) (var 0)
              Prf.hyp1 hi'.wk.wk Prf.hyp0 hj'.wk.wk
          exact hM.eqTrans hB.eqSymm
    exact rationalEq_trans hPair (rationalEq_of_eq hTarget)
  have h1 := determinant_conj_inv (Γ := Γ) P Q M (p + q) (shiftPerm_inv (Γ := Γ) p q)
  have h2 := determinant_congr_matEq _ (blockDiagMat (identityMat q) A q p) (p + q) hConj
  have h3 := rationalEq_of_eq (determinant_congr (Γ := Γ) (.eqRefl (blockDiagMat (identityMat q) A q p))
    (ipra_add_comm p q))
  have h4 := determinant_blockDiag_id_left (Γ := Γ) A q p
  exact rationalEq_trans (rationalEq_symm h1) (rationalEq_trans h2 (rationalEq_trans h3 h4))

theorem determinant_blockDiag (A B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockDiagMat A B p q) (p + q))
      (RationalArithmetic.multiply (determinant A p) (determinant B q)) := by
  let L := blockDiagMat A (identityMat q) p q
  let R := blockDiagMat (identityMat p) B p q
  have hLR : Γ ⊢[PRAAx] matEq (matMul L R (p + q) (p + q) (p + q)) (blockDiagMat A B p q) (p + q) (p + q) := by
    refine matEq_trans (blockDiagMat_mul A (identityMat q) (identityMat p) B p q) ?_
    refine matEq_intro _ _ _ _ ?_
    simp only [Syn.shift, subst_blockDiagMat, subst_matMul, subst_identityMat, PTm.subst_add]
    let A₂ := Syn.shift (Syn.shift A)
    let B₂ := Syn.shift (Syn.shift B)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hmulA := matMul_id_right (Γ := Δ) A₂ p₂ p₂
    have hmulB := matMul_id_left (Γ := Δ) B₂ q₂ q₂
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · have hL : (lt (var 0) p₂ :: lt (var 1) p₂ :: Δ) ⊢[PRAAx]
            cell (blockDiagMat (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
              (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (matMul A₂ (identityMat p₂) p₂ p₂ p₂) (var 1) (var 0) :=
          blockDiagMat_tl (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
            (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        have hR : (lt (var 0) p₂ :: lt (var 1) p₂ :: Δ) ⊢[PRAAx]
            cell (blockDiagMat A₂ B₂ p₂ q₂) (var 1) (var 0) ≐ cell A₂ (var 1) (var 0) :=
          blockDiagMat_tl A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        exact rationalEq_trans (rationalEq_of_eq hL)
          (rationalEq_trans (matEq_at hmulA.wk.wk Prf.hyp1 Prf.hyp0) (rationalEq_of_eq hR.eqSymm))
      · have hL : (le p₂ (var 0) :: lt (var 1) p₂ :: Δ) ⊢[PRAAx]
            cell (blockDiagMat (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
              (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_tr (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
            (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0 Prf.hyp0.wk.wk
        have hR : (le p₂ (var 0) :: lt (var 1) p₂ :: Δ) ⊢[PRAAx]
            cell (blockDiagMat A₂ B₂ p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_tr A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · have hL : (lt (var 0) p₂ :: le p₂ (var 1) :: Δ) ⊢[PRAAx]
            cell (blockDiagMat (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
              (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_bl (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
            (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0
        have hR : (lt (var 0) p₂ :: le p₂ (var 1) :: Δ) ⊢[PRAAx]
            cell (blockDiagMat A₂ B₂ p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_bl A₂ B₂ p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0
        exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
      · have hiq : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp1 Prf.hyp1.wk.wk
        have hjq : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx] lt (monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hL : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx]
            cell (blockDiagMat (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
              (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (matMul (identityMat q₂) B₂ q₂ q₂ q₂) (monus (var 1) p₂) (monus (var 0) p₂) :=
          blockDiagMat_br (matMul A₂ (identityMat p₂) p₂ p₂ p₂)
            (matMul (identityMat q₂) B₂ q₂ q₂ q₂) p₂ q₂ (var 1) (var 0)
            Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        have hR : (le p₂ (var 0) :: le p₂ (var 1) :: Δ) ⊢[PRAAx]
            cell (blockDiagMat A₂ B₂ p₂ q₂) (var 1) (var 0) ≐
            cell B₂ (monus (var 1) p₂) (monus (var 0) p₂) :=
          blockDiagMat_br A₂ B₂ p₂ q₂ (var 1) (var 0)
            Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_trans (rationalEq_of_eq hL)
          (rationalEq_trans (matEq_at hmulB.wk.wk hiq hjq) (rationalEq_of_eq hR.eqSymm))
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
