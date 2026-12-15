import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices

/-!
# Pivot-index Frobenius elimination matrices and one `p`-local Smith step

This module constructs pivot-indexed elementary elimination matrices over `ℚ`,
the 5-tuple packed elimination state `(S, L, L⁻¹, R, R⁻¹)` for `p`-local Smith
Normal Form, and proves that one elimination step preserves the Smith invariant
for all `k < M` and `k < N`:
- `colPivotElimMat M k v`, `rowPivotElimMat N k v` and their unimodularity
  (`unimodular_colPivotElim`, `unimodular_rowPivotElim`)
- `colElimVec`, `rowElimVec` for clearing row/column entries below/right of `(k, k)`
- 5-tuple packing (`packState`, `stS`, `stL`, `stLinv`, `stR`, `stRinv`)
- `smithOneStep`, `smithOneStep_congr`, `smithInv`, `smithInv_zero`,
  and `smithOneStep_preserves`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.RationalPivotElimination

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence subst_entry
  sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMatrixFiniteSums (scalarData subst_scalarData scalarBody scalar_body_at)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative multiply_commutative
  multiply_negative)
open RationalArgmin (rationalEq)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add integral_multiply
  integral_negative)
open RationalDivision (divide divide_congr subst_divide subtract subtract_self add_zero_left
  add_zero_right multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_divide_cancel rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode add_rationalEq_congr multiply_rationalEq_congr negative_rationalEq_congr
  rationalEq_zero_of_zabs_eq_zero)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_canonical embed_zero embed_one
  embed_add embed_multiply embed_congr embed_eq_iff subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra (isEq isLt condVal isEq_of_eq isEq_of_ne isEq_self isEq_congr
  isLt_of_lt isLt_of_le isLt_congr isLt_cases condVal_one condVal_zero condVal_congr
  subst_isEq subst_isLt subst_condVal subst_succ_eq_shift
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right
  matMul_cell_embedding subst_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr integralRect_congr_matEq
  subst_integralRect
  wellFormedRect wellFormedRect_intro wellFormedRect_at wellFormedRect_matMul
  identityMat subst_identityMat identityMat_diag identityMat_off
  unimodular subst_unimodular unimodular_identity unimodular_comp
  integral_zero integral_one integral_of_rationalEq integral_congr)
open RationalElementaryMatrices (swapIdx swapIdx_congr swapIdx_r swapIdx_s swapIdx_other swapIdx_lt
  swapMat matMul_swap_left matMul_swap_right unimodular_swap negVec subst_negVec negVec_at)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value)
open RationalPrimeValuationOrder (zle_refl zle_congr atLeast_congr_bound
  atLeast_zero_of_integral atLeast_of_rationalEq_zero atLeast_add atLeast_multiply
  integral_divide_of_le minValPivotRow minValPivotCol subst_minValPivotRow subst_minValPivotCol
  minValPivot_at nonzero_of_rationalEq)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
private theorem fin_succ_one {k : ℕ} : Fin.succ (1 : Fin (k + 1 + 1)) = (2 : Fin (k + 1 + 1 + 1)) := rfl
@[simp] private theorem up_inst_zero (a : PTm n) : Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
@[simp] private theorem up_inst_one (a : PTm n) : Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl
@[simp] private theorem up2_inst_one (a : PTm n) :
    Syn.up (Syn.up (Syn.inst a)) (1 : Fin (n + 1 + 1 + 1)) = var 1 := rfl
@[simp] private theorem up2_inst_two (a : PTm n) :
    Syn.up (Syn.up (Syn.inst a)) (2 : Fin (n + 1 + 1 + 1)) = Syn.shift (Syn.shift a) := rfl
@[simp] private theorem up3_zero {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (0 : Fin (n + 1 + 1 + 1)) = var 0 := rfl
@[simp] private theorem up3_one {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (1 : Fin (n + 1 + 1 + 1)) = var 1 := rfl
@[simp] private theorem up3_two {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (2 : Fin (n + 1 + 1 + 1)) = var 2 := rfl

/-! ## Private `IPRA` arithmetic and rational helpers -/

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a :=
  LeanProofs.IPRA.add_comm a b

private theorem ipra_add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] a + b + c ≐ a + (b + c) :=
  LeanProofs.IPRA.add_assoc a b c

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  LeanProofs.IPRA.le_add_left a b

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
  le_congr (LeanProofs.IPRA.add_succ c a) (.eqRefl (c + b)) (ipra_add_le_add_left c h)

private theorem ipra_lt_of_add_lt_add_left {a b c : PTm n}
    (h : Γ ⊢[PRAAx] lt (c + a) (c + b)) : Γ ⊢[PRAAx] lt a b :=
  ipra_le_of_add_le_add_right
    (le_congr ((LeanProofs.IPRA.add_succ c a).eqSymm.eqTrans (ipra_add_comm c (succ a)))
      (ipra_add_comm c b) h)

private theorem ipra_lt_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] lt a b)
    (h₂ : Γ ⊢[PRAAx] lt b c) : Γ ⊢[PRAAx] lt a c :=
  lt_of_lt_of_le h₁ (le_of_lt h₂)

private theorem ipra_add_monus_lt {k i M : PTm n} (hki : Γ ⊢[PRAAx] le k i)
    (hiM : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] lt (monus i k) (monus M k) := by
  have hi : Γ ⊢[PRAAx] i ≐ k + monus i k := LeanProofs.IPRA.eq_add_of_le hki
  have hM : Γ ⊢[PRAAx] M ≐ k + monus M k :=
    LeanProofs.IPRA.eq_add_of_le (le_trans hki (le_of_lt hiM))
  exact ipra_lt_of_add_lt_add_left (lt_congr hi hM hiM)

private theorem ipra_lt_add_offset {k r0 M : PTm n} (hk : Γ ⊢[PRAAx] lt k M)
    (hr0 : Γ ⊢[PRAAx] lt r0 (monus M k)) : Γ ⊢[PRAAx] lt (k + r0) M := by
  have hM : Γ ⊢[PRAAx] M ≐ k + monus M k := LeanProofs.IPRA.eq_add_of_le (le_of_lt hk)
  exact lt_congr (.eqRefl _) hM.eqSymm (ipra_add_lt_add_left k hr0)

private theorem cell_congr {A A' r r' c c' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hr : Γ ⊢[PRAAx] r ≐ r') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] cell A r c ≐ cell A' r' c' :=
  RationalMatrixAlgebra.cell_congr hA hr hc

private theorem entry_congr {v v' i i' : PTm n} (hv : Γ ⊢[PRAAx] v ≐ v') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] entry v i ≐ entry v' i' := by
  ipra_congr (entry (var 0) (var 1) : PTm 2) with [hv, hi] using [subst_entry]

private theorem atLeast_congr_rationalEq {p x y : PTm n} {k : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hxy : Γ ⊢[PRAAx] rationalEq x y)
    (hy : Γ ⊢[PRAAx] atLeast p k y) : Γ ⊢[PRAAx] atLeast p k x := by
  refine .impI ?_
  have hny : (nonzero x :: Γ) ⊢[PRAAx] nonzero y := nonzero_of_rationalEq Prf.hyp0 hxy.wk.eqSymm
  have cv := congr_value p x y hp.wk hny hxy.wk
  exact zle_congr (ZT.derive rfl) cv.andE₂.eqSymm (.impE hy.wk hny)

private theorem add_rationalEq_zero_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) : Γ ⊢[PRAAx] rationalEq (add a b) b := by
  have h1 : Γ ⊢[PRAAx] add a b ≐ add scalarZero b := add_rationalEq_congr ha (rationalEq_refl b)
  have h2 : Γ ⊢[PRAAx] add scalarZero b ≐ recode b := add_zero_left (Γ := Γ) b
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode b)

private theorem add_rationalEq_zero_right {a b : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) : Γ ⊢[PRAAx] rationalEq (add a b) a := by
  have h1 : Γ ⊢[PRAAx] add a b ≐ add a scalarZero := add_rationalEq_congr (rationalEq_refl a) hb
  have h2 : Γ ⊢[PRAAx] add a scalarZero ≐ recode a := add_zero_right (Γ := Γ) a
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode a)

private theorem rationalEq_add_zero_zero {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] rationalEq (add a b) scalarZero :=
  rationalEq_trans (add_rationalEq_zero_left ha) hb

private theorem rationalEq_mul_zero_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) : Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero := by
  have h1 : Γ ⊢[PRAAx] multiply a b ≐ multiply scalarZero b :=
    multiply_rationalEq_congr ha (rationalEq_refl b)
  have h2 : Γ ⊢[PRAAx] multiply scalarZero b ≐ scalarZero := multiply_zero_left (Γ := Γ) b
  exact rationalEq_of_eq (h1.eqTrans h2)

private theorem rationalEq_mul_zero_right {a b : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) : Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero := by
  have h1 : Γ ⊢[PRAAx] multiply a b ≐ multiply a scalarZero :=
    multiply_rationalEq_congr (rationalEq_refl a) hb
  have h2 : Γ ⊢[PRAAx] multiply a scalarZero ≐ scalarZero := multiply_zero_right (Γ := Γ) a
  exact rationalEq_of_eq (h1.eqTrans h2)

private theorem rationalEq_mul_one_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarOne) : Γ ⊢[PRAAx] rationalEq (multiply a b) b := by
  have h1 : Γ ⊢[PRAAx] multiply a b ≐ multiply scalarOne b :=
    multiply_rationalEq_congr ha (rationalEq_refl b)
  have h2 : Γ ⊢[PRAAx] multiply scalarOne b ≐ recode b := multiply_one_left (Γ := Γ) b
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode b)

private theorem rationalEq_mul_one_right {a b : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b scalarOne) : Γ ⊢[PRAAx] rationalEq (multiply a b) a := by
  have h1 : Γ ⊢[PRAAx] multiply a b ≐ multiply a scalarOne :=
    multiply_rationalEq_congr (rationalEq_refl a) hb
  have h2 : Γ ⊢[PRAAx] multiply a scalarOne ≐ recode a := multiply_one_right (Γ := Γ) a
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode a)

private theorem rationalEq_neg_recode (a : PTm n) :
    Γ ⊢[PRAAx] negative (recode a) ≐ negative a :=
  negative_rationalEq_congr (rationalEq_recode a)

private theorem rationalEq_add_neg_div_mul_left (a d : PTm n) (hd : Γ ⊢[PRAAx] nonzero d) :
    Γ ⊢[PRAAx] rationalEq (add a (multiply (negative (divide a d)) d)) scalarZero := by
  have c1 : Γ ⊢[PRAAx] multiply (negative (divide a d)) d ≐ multiply d (negative (divide a d)) :=
    multiply_commutative (Γ := Γ) (negative (divide a d)) d
  have c2 : Γ ⊢[PRAAx] multiply d (negative (divide a d)) ≐ negative (multiply d (divide a d)) :=
    multiply_negative (Γ := Γ) d (divide a d)
  have c3 : Γ ⊢[PRAAx] negative (multiply d (divide a d)) ≐ negative (multiply (divide a d) d) :=
    negative_congr (multiply_commutative (Γ := Γ) d (divide a d))
  have c4 : Γ ⊢[PRAAx] negative (multiply (divide a d) d) ≐ negative (recode a) :=
    negative_congr (multiply_divide_cancel (Γ := Γ) a d hd)
  have c5 : Γ ⊢[PRAAx] negative (recode a) ≐ negative a := rationalEq_neg_recode a
  have hmul : Γ ⊢[PRAAx] multiply (negative (divide a d)) d ≐ negative a :=
    c1.eqTrans (c2.eqTrans (c3.eqTrans (c4.eqTrans c5)))
  have hsub : Γ ⊢[PRAAx] add a (negative a) ≐ scalarZero := subtract_self (Γ := Γ) a
  exact rationalEq_of_eq ((add_congr (.eqRefl a) hmul).eqTrans hsub)

private theorem rationalEq_add_mul_neg_div_right (a d : PTm n) (hd : Γ ⊢[PRAAx] nonzero d) :
    Γ ⊢[PRAAx] rationalEq (add a (multiply d (negative (divide a d)))) scalarZero := by
  have c2 : Γ ⊢[PRAAx] multiply d (negative (divide a d)) ≐ negative (multiply d (divide a d)) :=
    multiply_negative (Γ := Γ) d (divide a d)
  have c3 : Γ ⊢[PRAAx] negative (multiply d (divide a d)) ≐ negative (multiply (divide a d) d) :=
    negative_congr (multiply_commutative (Γ := Γ) d (divide a d))
  have c4 : Γ ⊢[PRAAx] negative (multiply (divide a d) d) ≐ negative (recode a) :=
    negative_congr (multiply_divide_cancel (Γ := Γ) a d hd)
  have c5 : Γ ⊢[PRAAx] negative (recode a) ≐ negative a := rationalEq_neg_recode a
  have hmul : Γ ⊢[PRAAx] multiply d (negative (divide a d)) ≐ negative a :=
    c2.eqTrans (c3.eqTrans (c4.eqTrans c5))
  have hsub : Γ ⊢[PRAAx] add a (negative a) ≐ scalarZero := subtract_self (Γ := Γ) a
  exact rationalEq_of_eq ((add_congr (.eqRefl a) hmul).eqTrans hsub)

private theorem zabs_zero_of_not_nonzero {x : PTm n} (h : Γ ⊢[PRAAx] neg (nonzero x)) :
    Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero := by
  refine .orE (zero_or_succ (zabs (numeratorOf x))) Prf.hyp0 ?_
  exact .botE _ (.impE h.wk (Order.zero_lt_of_eq_succ Prf.hyp0))

private theorem rationalEq_zero_of_not_nonzero {x : PTm n} (h : Γ ⊢[PRAAx] neg (nonzero x)) :
    Γ ⊢[PRAAx] rationalEq x scalarZero :=
  rationalEq_zero_of_zabs_eq_zero (zabs_zero_of_not_nonzero h)

/-! ## Section 1A: Pivot-index Frobenius elimination matrices -/

private def colPivotElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isLt (fstT (var 2)) (var 0) * isEq (var 1) (fstT (var 2)))
      (entry (sndT (var 2)) (var 0)) scalarZero)

/-- `M × M` lower unitriangular matrix placing `entry v i` at `(i, k)` for `k < i < M`. -/
def colPivotElimMat (M k v : PTm n) : PTm n :=
  table colPivotElimBody M M (pairT k v)

ipra_subst colPivotElimMat [subst_table, subst_pairT]

theorem colPivotElimMat_at (M k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (colPivotElimMat M k v) i j ≐
      condVal (isEq i j) scalarOne
        (condVal (isLt k i * isEq j k) (entry v i) scalarZero) := by
  refine (table_lookup colPivotElimBody M M (pairT k v) i j hi hj).eqTrans ?_
  simp only [colPivotElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    subst_fstT, subst_sndT, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr
      (congrMul (isLt_congr (fst_pair k v) (.eqRefl i)) (isEq_congr (.eqRefl j) (fst_pair k v)))
      (entry_congr (snd_pair k v) (.eqRefl i)) (.eqRefl _))

theorem colPivotElimMat_diag (M k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (colPivotElimMat M k v) i j ≐ scalarOne :=
  (colPivotElimMat_at M k v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem colPivotElimMat_hit (M k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) (hki : Γ ⊢[PRAAx] lt k i) (hjk : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] cell (colPivotElimMat M k v) i j ≐ entry v i := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl k Fm.bot (lt_congr (.eqRefl k) (Prf.hyp0.eqTrans hjk.wk) hki.wk))
  have b0 := (colPivotElimMat_at M k v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isLt k i * isEq j k ≐ one :=
    (congrMul (isLt_of_lt hki) (isEq_of_eq hjk)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem colPivotElimMat_miss (M k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] le i k ⋎ neg (j ≐ k)) :
    Γ ⊢[PRAAx] cell (colPivotElimMat M k v) i j ≐ scalarZero := by
  have b0 := (colPivotElimMat_at M k v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isLt k i * isEq j k ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isLt_of_le Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_colPivotElimMat (p M k v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (colPivotElimMat M k v) M M := by
  refine integralRect_intro p (colPivotElimMat M k v) M M ?_
  simp only [Syn.shift, subst_colPivotElimMat]
  let p₁ := Syn.shift p
  let M₁ := Syn.shift M
  let k₁ := Syn.shift k
  let v₁ := Syn.shift v
  let p₂ := Syn.shift p₁
  let M₂ := Syn.shift M₁
  let k₂ := Syn.shift k₁
  let v₂ := Syn.shift v₁
  let Δ := lt (var 0) M₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, p₁, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, subst_succ_eq_shift] using hp.shift.shift.wk.wk
  have hv₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶ lt (Syn.shift k₁) (var 0) ⟶
      integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
    simpa only [p₁, M₁, k₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_integral,
      subst_entry, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using hv.shift
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₂) ⟶ lt (Syn.shift k₂) (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, M₂, k₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using hv₁.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) M₂ := Prf.hyp0
  have hmain : Δ ⊢[PRAAx] integral p₂ (cell (colPivotElimMat M₂ k₂ v₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (colPivotElimMat_diag M₂ k₂ v₂ (var 1) (var 0) hi.wk hj.wk Prf.hyp0).eqSymm
        (integral_one p₂ hp₂.wk)
    · refine .orE (lt_or_le k₂ (var 1)) ?_ ?_
      · refine .orE (eq_or_ne (var 0) k₂) ?_ ?_
        · let Δh := ((var 0 ≐ k₂) :: lt k₂ (var 1) :: neg (var 1 ≐ var 0) :: Δ)
          have hint : Δh ⊢[PRAAx] integral p₂ (entry v₂ (var 1)) := by
            have hstep : Δh ⊢[PRAAx]
                lt (var 1) M₂ ⟶ lt k₂ (var 1) ⟶ integral p₂ (entry v₂ (var 1)) := by
              simpa only [Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var,
                Syn.inst_zero, Syn.subst_inst_shift] using
                (hv₂.wk.wk.wk.allE (var 1) : Δh ⊢[PRAAx] _)
            exact .impE (.impE hstep hi.wk.wk.wk) Prf.hyp1
          exact integral_congr (.eqRefl p₂)
            (colPivotElimMat_hit M₂ k₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk
              Prf.hyp1 Prf.hyp0).eqSymm hint
        · exact integral_congr (.eqRefl p₂)
            (colPivotElimMat_miss M₂ k₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk
              Prf.hyp1.wk (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)
      · exact integral_congr (.eqRefl p₂)
          (colPivotElimMat_miss M₂ k₂ v₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
            Prf.hyp1 (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
  simpa only [Δ, p₂, M₂, k₂, v₂, p₁, M₁, k₁, v₁, Syn.shift] using hmain

theorem matMul_colPivotElim_left_miss (A M N k v i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hle : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (colPivotElimMat M k v) A M M N) i j) (cell A i j) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody i
      (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j i
    have hL := (matrix_lookup (colPivotElimMat M k v) M M i i hi hi).eqTrans
      ((embed_congr (colPivotElimMat_diag M k v i i hi hi (.eqRefl i))).eqTrans embed_one)
    have hA := matrix_lookup A M N i j hi hj
    have hmul : Γ ⊢[PRAAx] GaussianRationalHorner.qmul qone (embed (cell A i j)) ≐ embed (cell A i j) :=
      one_mul_canonical (Γ := Γ) (embed (cell A i j)) (embed_canonical (Γ := Γ) (cell A i j))
    exact hbody.eqTrans ((qmul_congr hL hA).eqTrans hmul)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [ht]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let t : PTm (n + 1) := var 0
    let Δ := neg (t ≐ i₁) :: lt t M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hle₁ : Δ ⊢[PRAAx] le i₁ k₁ := by
      simpa only [Δ, i₁, k₁, Fm.shift, subst_le, Syn.shift] using hle.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (i₁ ≐ t) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (t ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hL : Δ ⊢[PRAAx] cell (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) i₁ t ≐ qzero :=
      (matrix_lookup (colPivotElimMat M₁ k₁ v₁) M₁ M₁ i₁ t hi₁ Prf.hyp1).eqTrans
        ((embed_congr (colPivotElimMat_miss M₁ k₁ v₁ i₁ t hi₁ Prf.hyp1 hne (.orI₁ hle₁))).eqTrans
          embed_zero)
    have hbody := scalar_body_at (Γ := Δ)
      (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) (matrix A₁ M₁ N₁) i₁ j₁ t
    have hmul : Δ ⊢[PRAAx] GaussianRationalHorner.qmul
        (cell (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) i₁ t)
        (cell (matrix A₁ M₁ N₁) t j₁) ≐ qzero :=
      (qmul_congr hL (.eqRefl _)).eqTrans (qmul_zero_left _)
    simpa only [Δ, A₁, M₁, N₁, k₁, v₁, i₁, j₁, t, Syn.shift] using hbody.eqTrans hmul
  have hsum := RationalMatrixAlgebra.qsum_single_term scalarBody M i
    (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j)
    (embed (cell A i j)) hi (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding (colPivotElimMat M k v) A M M N i j hi hj).eqTrans hsum)

theorem matMul_colPivotElim_left_hit (A M N k v i j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k M) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hki : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (colPivotElimMat M k v) A M M N) i j)
      (add (cell A i j) (multiply (entry v i) (cell A k j))) := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ k) :=
    .impI (lt_irrefl k Fm.bot (lt_congr (.eqRefl k) Prf.hyp0 hki.wk))
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody i
      (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j i
    have hL := (matrix_lookup (colPivotElimMat M k v) M M i i hi hi).eqTrans
      ((embed_congr (colPivotElimMat_diag M k v i i hi hi (.eqRefl i))).eqTrans embed_one)
    have hA := matrix_lookup A M N i j hi hj
    have hmul : Γ ⊢[PRAAx] GaussianRationalHorner.qmul qone (embed (cell A i j)) ≐ embed (cell A i j) :=
      one_mul_canonical (Γ := Γ) (embed (cell A i j)) (embed_canonical (Γ := Γ) (cell A i j))
    exact hbody.eqTrans ((qmul_congr hL hA).eqTrans hmul)
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody k
      (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j) ≐
      embed (multiply (entry v i) (cell A k j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j k
    have hL := (matrix_lookup (colPivotElimMat M k v) M M i k hi hk).eqTrans
      (embed_congr (colPivotElimMat_hit M k v i k hi hk hki (.eqRefl k)))
    have hA := matrix_lookup A M N k j hk hj
    exact hbody.eqTrans ((qmul_congr hL hA).eqTrans (embed_multiply (entry v i) (cell A k j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      neg (var 0 ≐ Syn.shift k) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [ht]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let t : PTm (n + 1) := var 0
    let Δ := neg (t ≐ k₁) :: neg (t ≐ i₁) :: lt t M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk.wk
    have hne_it : Δ ⊢[PRAAx] neg (i₁ ≐ t) :=
      .impI (.impE (Prf.hyp1 : Δ ⊢[PRAAx] neg (t ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hL : Δ ⊢[PRAAx] cell (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) i₁ t ≐ qzero :=
      (matrix_lookup (colPivotElimMat M₁ k₁ v₁) M₁ M₁ i₁ t hi₁ Prf.hyp1.wk).eqTrans
        ((embed_congr (colPivotElimMat_miss M₁ k₁ v₁ i₁ t hi₁ Prf.hyp1.wk hne_it
          (.orI₂ Prf.hyp0))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ)
      (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) (matrix A₁ M₁ N₁) i₁ j₁ t
    have hmul : Δ ⊢[PRAAx] GaussianRationalHorner.qmul
        (cell (matrix (colPivotElimMat M₁ k₁ v₁) M₁ M₁) i₁ t)
        (cell (matrix A₁ M₁ N₁) t j₁) ≐ qzero :=
      (qmul_congr hL (.eqRefl _)).eqTrans (qmul_zero_left _)
    simpa only [Δ, A₁, M₁, N₁, k₁, v₁, i₁, j₁, t, Syn.shift] using hbody.eqTrans hmul
  have hsum := RationalMatrixAlgebra.qsum_two_terms scalarBody M i k
    (scalarData (matrix (colPivotElimMat M k v) M M) (matrix A M N) i j)
    (embed (cell A i j)) (embed (multiply (entry v i) (cell A k j)))
    hi hk hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding (colPivotElimMat M k v) A M M N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

private theorem matMul_colPivotElim_cancel (M k u w : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u) (var 0)) (entry (Syn.shift w) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (colPivotElimMat M k u) (colPivotElimMat M k w) M M M)
      (identityMat M) M M := by
  refine matEq_intro _ _ _ _ ?_
  let M₁ := Syn.shift M
  let k₁ := Syn.shift k
  let u₁ := Syn.shift u
  let w₁ := Syn.shift w
  let M₂ := Syn.shift M₁
  let k₂ := Syn.shift k₁
  let u₂ := Syn.shift u₁
  let w₂ := Syn.shift w₁
  let Δ := lt (var 0) M₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) M₂ := Prf.hyp0
  have h₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶ lt (Syn.shift k₁) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u₁) (var 0)) (entry (Syn.shift w₁) (var 0))) scalarZero) := by
    simpa only [M₁, k₁, u₁, w₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
      RationalArgmin.subst_rationalEq, subst_add, subst_entry, subst_scalarZero, Syn.subst_var,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using h.shift
  have h₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₂) ⟶ lt (Syn.shift k₂) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u₂) (var 0)) (entry (Syn.shift w₂) (var 0))) scalarZero) := by
    simpa only [Δ, M₂, k₂, u₂, w₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq, subst_add, subst_entry,
      subst_scalarZero, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using h₁.shift.wk.wk
  have hmain : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (colPivotElimMat M₂ k₂ u₂) (colPivotElimMat M₂ k₂ w₂) M₂ M₂ M₂) (var 1) (var 0))
      (cell (identityMat M₂) (var 1) (var 0)) := by
    refine .orE (lt_or_le k₂ (var 1)) ?_ ?_
    · have hkM : (lt k₂ (var 1) :: Δ) ⊢[PRAAx] lt k₂ M₂ := ipra_lt_trans Prf.hyp0 hi.wk
      have hL := matMul_colPivotElim_left_hit (colPivotElimMat M₂ k₂ w₂) M₂ M₂ k₂ u₂ (var 1) (var 0)
        hkM hi.wk hj.wk Prf.hyp0
      refine .orE (eq_or_ne (var 0) k₂) ?_ ?_
      · let Δ0 := ((var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ)
        have hne_ij : Δ0 ⊢[PRAAx] neg (var 1 ≐ var 0) :=
          .impI (lt_irrefl k₂ Fm.bot (lt_congr (.eqRefl k₂)
            ((Prf.hyp0 : ((var 1 ≐ var 0) :: Δ0) ⊢[PRAAx] var 1 ≐ var 0).eqTrans
              (Prf.hyp0 : Δ0 ⊢[PRAAx] var 0 ≐ k₂).wk)
            (Prf.hyp1 : Δ0 ⊢[PRAAx] lt k₂ (var 1)).wk))
        have hW_ij := colPivotElimMat_hit M₂ k₂ w₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
          Prf.hyp1 Prf.hyp0
        have hW_kj := colPivotElimMat_diag M₂ k₂ w₂ k₂ (var 0) hkM.wk hj.wk.wk Prf.hyp0.eqSymm
        have hmul : Δ0 ⊢[PRAAx]
            multiply (entry u₂ (var 1)) (cell (colPivotElimMat M₂ k₂ w₂) k₂ (var 0)) ≐
              recode (entry u₂ (var 1)) :=
          (multiply_congr (.eqRefl _) hW_kj).eqTrans (multiply_one_right (Γ := Δ0) _)
        have hspec : Δ0 ⊢[PRAAx]
            rationalEq (add (entry u₂ (var 1)) (entry w₂ (var 1))) scalarZero :=
          Prf.impE (Prf.impE (by
            simpa only [Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq, subst_add,
              subst_entry, subst_scalarZero, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] using (h₂.wk.wk.allE (var 1) : Δ0 ⊢[PRAAx] _)) hi.wk.wk) Prf.hyp1
        have hsum0 : Δ0 ⊢[PRAAx]
            rationalEq (add (entry w₂ (var 1)) (entry u₂ (var 1))) scalarZero :=
          rationalEq_trans (rationalEq_of_eq (add_commutative (Γ := Δ0) _ _)) hspec
        have hcomb := rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr (rationalEq_of_eq hW_ij)
          (rationalEq_trans (rationalEq_of_eq hmul) (rationalEq_recode _)))) hsum0
        have hid := identityMat_off M₂ (var 1) (var 0) hi.wk.wk hj.wk.wk hne_ij
        exact rationalEq_trans hL.wk (rationalEq_trans hcomb (rationalEq_of_eq hid.eqSymm))
      · have hkM' : (neg (var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ) ⊢[PRAAx] lt k₂ M₂ := hkM.wk
        have hne_kj : (neg (var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ) ⊢[PRAAx] neg (k₂ ≐ var 0) :=
          .impI (.impE (Prf.hyp0 : (neg (var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ) ⊢[PRAAx] _).wk
            Prf.hyp0.eqSymm)
        have hW_kj := colPivotElimMat_miss M₂ k₂ w₂ k₂ (var 0) hkM' hj.wk.wk hne_kj (.orI₁ (le_refl k₂))
        have hmul0 := rationalEq_mul_zero_right (a := entry u₂ (var 1)) (rationalEq_of_eq hW_kj)
        have hadd := add_rationalEq_zero_right (a := cell (colPivotElimMat M₂ k₂ w₂) (var 1) (var 0)) hmul0
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · let Δe := ((var 1 ≐ var 0) :: neg (var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ)
          have hW_ij : Δe ⊢[PRAAx] _ := colPivotElimMat_diag M₂ k₂ w₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δe ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          have hid : Δe ⊢[PRAAx] _ := identityMat_diag M₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δe ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          exact rationalEq_trans hL.wk.wk (rationalEq_trans hadd.wk (rationalEq_of_eq (hW_ij.eqTrans hid.eqSymm)))
        · let Δn := (neg (var 1 ≐ var 0) :: neg (var 0 ≐ k₂) :: lt k₂ (var 1) :: Δ)
          have hW_ij : Δn ⊢[PRAAx] _ := colPivotElimMat_miss M₂ k₂ w₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δn ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0 (.orI₂ Prf.hyp1)
          have hid : Δn ⊢[PRAAx] _ := identityMat_off M₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δn ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          exact rationalEq_trans hL.wk.wk (rationalEq_trans hadd.wk (rationalEq_of_eq (hW_ij.eqTrans hid.eqSymm)))
    · have hL := matMul_colPivotElim_left_miss (colPivotElimMat M₂ k₂ w₂) M₂ M₂ k₂ u₂ (var 1) (var 0)
        hi.wk hj.wk Prf.hyp0
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · let Δle := ((var 1 ≐ var 0) :: le (var 1) k₂ :: Δ)
        have hW : Δle ⊢[PRAAx] _ := colPivotElimMat_diag M₂ k₂ w₂ (var 1) (var 0)
          (hi.wk.wk : Δle ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        have hid : Δle ⊢[PRAAx] _ := identityMat_diag M₂ (var 1) (var 0)
          (hi.wk.wk : Δle ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        exact rationalEq_trans hL.wk (rationalEq_of_eq (hW.eqTrans hid.eqSymm))
      · let Δln := (neg (var 1 ≐ var 0) :: le (var 1) k₂ :: Δ)
        have hW : Δln ⊢[PRAAx] _ := colPivotElimMat_miss M₂ k₂ w₂ (var 1) (var 0)
          (hi.wk.wk : Δln ⊢[PRAAx] _) hj.wk.wk Prf.hyp0 (.orI₁ Prf.hyp1)
        have hid : Δln ⊢[PRAAx] _ := identityMat_off M₂ (var 1) (var 0)
          (hi.wk.wk : Δln ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        exact rationalEq_trans hL.wk (rationalEq_of_eq (hW.eqTrans hid.eqSymm))
  simpa only [Δ, M₂, k₂, u₂, w₂, M₁, k₁, u₁, w₁, Syn.shift, subst_matMul, subst_colPivotElimMat,
    subst_identityMat] using hmain

theorem unimodular_colPivotElim (p M k v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (colPivotElimMat M k v) (colPivotElimMat M k (negVec M v)) M := by
  have hvNeg : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (negVec M v)) (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p
    let M₁ := Syn.shift M
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let Δ := lt k₁ (var 0) :: lt (var 0) M₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime,
        subst_succ_eq_shift] using hp.shift.wk.wk
    have hv₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶
        lt (Syn.shift k₁) (var 0) ⟶ integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
      simpa only [p₁, M₁, k₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_integral,
        subst_entry, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
        subst_succ_eq_shift] using hv.shift
    have hall : Δ ⊢[PRAAx] lt (var 0) M₁ ⟶ lt k₁ (var 0) ⟶
        integral p₁ (entry v₁ (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using hv₁.wk.wk.allE (var 0)
    have hvi : Δ ⊢[PRAAx] integral p₁ (entry v₁ (var 0)) := .impE (.impE hall Prf.hyp1) Prf.hyp0
    have heq : Δ ⊢[PRAAx] entry (negVec M₁ v₁) (var 0) ≐ negative (entry v₁ (var 0)) :=
      negVec_at M₁ v₁ (var 0) Prf.hyp1
    have hret : Δ ⊢[PRAAx] integral p₁ (entry (negVec M₁ v₁) (var 0)) :=
      integral_congr (.eqRefl p₁) heq.eqSymm (integral_negative p₁ _ hp₁ hvi)
    simpa only [Δ, p₁, M₁, k₁, v₁, Syn.shift, subst_negVec] using hret
  have hcancel1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0))
        (entry (Syn.shift (negVec M v)) (var 0))) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let M₁ := Syn.shift M
    let v₁ := Syn.shift v
    let Δ := lt (Syn.shift k) (var 0) :: lt (var 0) M₁ :: Γ.map Fm.shift
    have he : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (entry (negVec M₁ v₁) (var 0)) ≐
        add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) :=
      add_congr (.eqRefl _) (negVec_at M₁ v₁ (var 0) Prf.hyp1)
    have hsub : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) ≐ scalarZero :=
      subtract_self (Γ := Δ) _
    simpa only [Δ, M₁, v₁, Syn.shift, subst_negVec] using rationalEq_of_eq (he.eqTrans hsub)
  have hcancel2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift (negVec M v)) (var 0))
        (entry (Syn.shift v) (var 0))) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let M₁ := Syn.shift M
    let v₁ := Syn.shift v
    let Δ := lt (Syn.shift k) (var 0) :: lt (var 0) M₁ :: Γ.map Fm.shift
    have hneg := negVec_at (Γ := Δ) M₁ v₁ (var 0) Prf.hyp1
    have h1 : Δ ⊢[PRAAx] add (entry (negVec M₁ v₁) (var 0)) (entry v₁ (var 0)) ≐
        add (negative (entry v₁ (var 0))) (entry v₁ (var 0)) :=
      add_congr hneg (.eqRefl _)
    have h2 : Δ ⊢[PRAAx] add (negative (entry v₁ (var 0))) (entry v₁ (var 0)) ≐
        add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) :=
      add_commutative (Γ := Δ) _ _
    have h3 : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) ≐ scalarZero :=
      subtract_self (Γ := Δ) _
    simpa only [Δ, M₁, v₁, Syn.shift, subst_negVec] using rationalEq_of_eq (h1.eqTrans (h2.eqTrans h3))
  exact .andI (integralRect_colPivotElimMat p M k v hp hv)
    (.andI (integralRect_colPivotElimMat p M k (negVec M v) hp hvNeg)
      (.andI (matMul_colPivotElim_cancel M k v (negVec M v) hcancel1)
        (matMul_colPivotElim_cancel M k (negVec M v) v hcancel2)))

private def rowPivotElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isLt (fstT (var 2)) (var 1) * isEq (var 0) (fstT (var 2)))
      (entry (sndT (var 2)) (var 1)) scalarZero)

/-- `N × N` upper unitriangular matrix placing `entry v j` at `(k, j)` for `k < j < N`. -/
def rowPivotElimMat (N k v : PTm n) : PTm n :=
  table rowPivotElimBody N N (pairT k v)

ipra_subst rowPivotElimMat [subst_table, subst_pairT]

theorem rowPivotElimMat_at (N k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rowPivotElimMat N k v) i j ≐
      condVal (isEq i j) scalarOne
        (condVal (isLt k j * isEq i k) (entry v j) scalarZero) := by
  refine (table_lookup rowPivotElimBody N N (pairT k v) i j hi hj).eqTrans ?_
  simp only [rowPivotElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    subst_fstT, subst_sndT, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr
      (congrMul (isLt_congr (fst_pair k v) (.eqRefl j)) (isEq_congr (.eqRefl i) (fst_pair k v)))
      (entry_congr (snd_pair k v) (.eqRefl j)) (.eqRefl _))

theorem rowPivotElimMat_diag (N k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (rowPivotElimMat N k v) i j ≐ scalarOne :=
  (rowPivotElimMat_at N k v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem rowPivotElimMat_hit (N k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hik : Γ ⊢[PRAAx] i ≐ k) (hkj : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] cell (rowPivotElimMat N k v) i j ≐ entry v j := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl k Fm.bot (lt_congr (.eqRefl k) (Prf.hyp0.eqSymm.eqTrans hik.wk) hkj.wk))
  have b0 := (rowPivotElimMat_at N k v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isLt k j * isEq i k ≐ one :=
    (congrMul (isLt_of_lt hkj) (isEq_of_eq hik)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem rowPivotElimMat_miss (N k v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] neg (i ≐ k) ⋎ le j k) :
    Γ ⊢[PRAAx] cell (rowPivotElimMat N k v) i j ≐ scalarZero := by
  have b0 := (rowPivotElimMat_at N k v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isLt k j * isEq i k ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
    · exact (congrMul (isLt_of_le Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_rowPivotElimMat (p N k v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (rowPivotElimMat N k v) N N := by
  refine integralRect_intro p (rowPivotElimMat N k v) N N ?_
  simp only [Syn.shift, subst_rowPivotElimMat]
  let p₁ := Syn.shift p
  let N₁ := Syn.shift N
  let k₁ := Syn.shift k
  let v₁ := Syn.shift v
  let p₂ := Syn.shift p₁
  let N₂ := Syn.shift N₁
  let k₂ := Syn.shift k₁
  let v₂ := Syn.shift v₁
  let Δ := lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, p₁, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, subst_succ_eq_shift] using hp.shift.shift.wk.wk
  have hv₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶ lt (Syn.shift k₁) (var 0) ⟶
      integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
    simpa only [p₁, N₁, k₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_integral,
      subst_entry, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using hv.shift
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶ lt (Syn.shift k₂) (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, N₂, k₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using hv₁.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) N₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp0
  have hmain : Δ ⊢[PRAAx] integral p₂ (cell (rowPivotElimMat N₂ k₂ v₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (rowPivotElimMat_diag N₂ k₂ v₂ (var 1) (var 0) hi.wk hj.wk Prf.hyp0).eqSymm
        (integral_one p₂ hp₂.wk)
    · refine .orE (lt_or_le k₂ (var 0)) ?_ ?_
      · refine .orE (eq_or_ne (var 1) k₂) ?_ ?_
        · let Δh := ((var 1 ≐ k₂) :: lt k₂ (var 0) :: neg (var 1 ≐ var 0) :: Δ)
          have hint : Δh ⊢[PRAAx] integral p₂ (entry v₂ (var 0)) := by
            have hstep : Δh ⊢[PRAAx]
                lt (var 0) N₂ ⟶ lt k₂ (var 0) ⟶ integral p₂ (entry v₂ (var 0)) := by
              simpa only [Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var,
                Syn.inst_zero, Syn.subst_inst_shift] using
                (hv₂.wk.wk.wk.allE (var 0) : Δh ⊢[PRAAx] _)
            exact .impE (.impE hstep hj.wk.wk.wk) Prf.hyp1
          exact integral_congr (.eqRefl p₂)
            (rowPivotElimMat_hit N₂ k₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk
              Prf.hyp0 Prf.hyp1).eqSymm hint
        · exact integral_congr (.eqRefl p₂)
            (rowPivotElimMat_miss N₂ k₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk
              Prf.hyp1.wk (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)
      · exact integral_congr (.eqRefl p₂)
          (rowPivotElimMat_miss N₂ k₂ v₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
            Prf.hyp1 (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
  simpa only [Δ, p₂, N₂, k₂, v₂, p₁, N₁, k₁, v₁, Syn.shift] using hmain

theorem matMul_rowPivotElim_right_miss (A M N k v i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hle : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (rowPivotElimMat N k v) M N N) i j) (cell A i j) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j j
    have hA := matrix_lookup A M N i j hi hj
    have hR := (matrix_lookup (rowPivotElimMat N k v) N N j j hj hj).eqTrans
      ((embed_congr (rowPivotElimMat_diag N k v j j hj hj (.eqRefl j))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (qmul_one_right _ (embed_canonical (Γ := Γ) _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j)) ≐ qzero) := by
    ipra_enter [ht]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let t : PTm (n + 1) := var 0
    let Δ := neg (t ≐ j₁) :: lt t N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk
    have hle₁ : Δ ⊢[PRAAx] le j₁ k₁ := by
      simpa only [Δ, j₁, k₁, Fm.shift, subst_le, Syn.shift] using hle.shift.wk.wk
    have hR : Δ ⊢[PRAAx] cell (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) t j₁ ≐ qzero :=
      (matrix_lookup (rowPivotElimMat N₁ k₁ v₁) N₁ N₁ t j₁ Prf.hyp1 hj₁).eqTrans
        ((embed_congr (rowPivotElimMat_miss N₁ k₁ v₁ t j₁ Prf.hyp1 hj₁ Prf.hyp0
          (.orI₂ hle₁))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ)
      (matrix A₁ M₁ N₁) (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) i₁ j₁ t
    have hmul : Δ ⊢[PRAAx] GaussianRationalHorner.qmul (cell (matrix A₁ M₁ N₁) i₁ t)
        (cell (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) t j₁) ≐ qzero :=
      (qmul_congr (.eqRefl _) hR).eqTrans (qmul_zero_right _)
    simpa only [Δ, A₁, M₁, N₁, k₁, v₁, i₁, j₁, t, Syn.shift] using hbody.eqTrans hmul
  have hsum := RationalMatrixAlgebra.qsum_single_term scalarBody N j
    (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j)
    (embed (cell A i j)) hj (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (rowPivotElimMat N k v) M N N i j hi hj).eqTrans hsum)

theorem matMul_rowPivotElim_right_hit (A M N k v i j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hkj : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (rowPivotElimMat N k v) M N N) i j)
      (add (cell A i j) (multiply (cell A i k) (entry v j))) := by
  have hne : Γ ⊢[PRAAx] neg (j ≐ k) :=
    .impI (lt_irrefl k Fm.bot (lt_congr (.eqRefl k) Prf.hyp0 hkj.wk))
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j j
    have hA := matrix_lookup A M N i j hi hj
    have hR := (matrix_lookup (rowPivotElimMat N k v) N N j j hj hj).eqTrans
      ((embed_congr (rowPivotElimMat_diag N k v j j hj hj (.eqRefl j))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (qmul_one_right _ (embed_canonical (Γ := Γ) _)))
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody k
      (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j) ≐
      embed (multiply (cell A i k) (entry v j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j k
    have hA := matrix_lookup A M N i k hi hk
    have hR := (matrix_lookup (rowPivotElimMat N k v) N N k j hk hj).eqTrans
      (embed_congr (rowPivotElimMat_hit N k v k j hk hj (.eqRefl k) hkj))
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (embed_multiply (cell A i k) (entry v j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      neg (var 0 ≐ Syn.shift k) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j)) ≐ qzero) := by
    ipra_enter [ht]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let t : PTm (n + 1) := var 0
    let Δ := neg (t ≐ k₁) :: neg (t ≐ j₁) :: lt t N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk.wk
    have hR : Δ ⊢[PRAAx] cell (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) t j₁ ≐ qzero :=
      (matrix_lookup (rowPivotElimMat N₁ k₁ v₁) N₁ N₁ t j₁ Prf.hyp1.wk hj₁).eqTrans
        ((embed_congr (rowPivotElimMat_miss N₁ k₁ v₁ t j₁ Prf.hyp1.wk hj₁ Prf.hyp1
          (.orI₁ Prf.hyp0))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ)
      (matrix A₁ M₁ N₁) (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) i₁ j₁ t
    have hmul : Δ ⊢[PRAAx] GaussianRationalHorner.qmul (cell (matrix A₁ M₁ N₁) i₁ t)
        (cell (matrix (rowPivotElimMat N₁ k₁ v₁) N₁ N₁) t j₁) ≐ qzero :=
      (qmul_congr (.eqRefl _) hR).eqTrans (qmul_zero_right _)
    simpa only [Δ, A₁, M₁, N₁, k₁, v₁, i₁, j₁, t, Syn.shift] using hbody.eqTrans hmul
  have hsum := RationalMatrixAlgebra.qsum_two_terms scalarBody N j k
    (scalarData (matrix A M N) (matrix (rowPivotElimMat N k v) N N) i j)
    (embed (cell A i j)) (embed (multiply (cell A i k) (entry v j)))
    hj hk hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (rowPivotElimMat N k v) M N N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

private theorem matMul_rowPivotElim_cancel (N k u w : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u) (var 0)) (entry (Syn.shift w) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (rowPivotElimMat N k u) (rowPivotElimMat N k w) N N N)
      (identityMat N) N N := by
  refine matEq_intro _ _ _ _ ?_
  let N₁ := Syn.shift N
  let k₁ := Syn.shift k
  let u₁ := Syn.shift u
  let w₁ := Syn.shift w
  let N₂ := Syn.shift N₁
  let k₂ := Syn.shift k₁
  let u₂ := Syn.shift u₁
  let w₂ := Syn.shift w₁
  let Δ := lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp0
  have h₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶ lt (Syn.shift k₁) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u₁) (var 0)) (entry (Syn.shift w₁) (var 0))) scalarZero) := by
    simpa only [N₁, k₁, u₁, w₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
      RationalArgmin.subst_rationalEq, subst_add, subst_entry, subst_scalarZero, Syn.subst_var,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using h.shift
  have h₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶ lt (Syn.shift k₂) (var 0) ⟶
      rationalEq (add (entry (Syn.shift u₂) (var 0)) (entry (Syn.shift w₂) (var 0))) scalarZero) := by
    simpa only [Δ, N₂, k₂, u₂, w₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq, subst_add, subst_entry,
      subst_scalarZero, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using h₁.shift.wk.wk
  have hmain : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (rowPivotElimMat N₂ k₂ u₂) (rowPivotElimMat N₂ k₂ w₂) N₂ N₂ N₂) (var 1) (var 0))
      (cell (identityMat N₂) (var 1) (var 0)) := by
    refine .orE (lt_or_le k₂ (var 0)) ?_ ?_
    · have hkN : (lt k₂ (var 0) :: Δ) ⊢[PRAAx] lt k₂ N₂ := ipra_lt_trans Prf.hyp0 hj.wk
      have hR := matMul_rowPivotElim_right_hit (rowPivotElimMat N₂ k₂ u₂) N₂ N₂ k₂ w₂ (var 1) (var 0)
        hkN hi.wk hj.wk Prf.hyp0
      refine .orE (eq_or_ne (var 1) k₂) ?_ ?_
      · let Δ1 := ((var 1 ≐ k₂) :: lt k₂ (var 0) :: Δ)
        have hne_ij : Δ1 ⊢[PRAAx] neg (var 1 ≐ var 0) :=
          .impI (lt_irrefl k₂ Fm.bot (lt_congr (.eqRefl k₂)
            ((Prf.hyp0 : ((var 1 ≐ var 0) :: Δ1) ⊢[PRAAx] var 1 ≐ var 0).eqSymm.eqTrans
              (Prf.hyp0 : Δ1 ⊢[PRAAx] var 1 ≐ k₂).wk)
            (Prf.hyp1 : Δ1 ⊢[PRAAx] lt k₂ (var 0)).wk))
        have hU_ij := rowPivotElimMat_hit N₂ k₂ u₂ (var 1) (var 0) hi.wk.wk hj.wk.wk Prf.hyp0 Prf.hyp1
        have hU_ik := rowPivotElimMat_diag N₂ k₂ u₂ (var 1) k₂ hi.wk.wk hkN.wk Prf.hyp0
        have hmul : Δ1 ⊢[PRAAx]
            multiply (cell (rowPivotElimMat N₂ k₂ u₂) (var 1) k₂) (entry w₂ (var 0)) ≐
              recode (entry w₂ (var 0)) :=
          (multiply_congr hU_ik (.eqRefl _)).eqTrans (multiply_one_left (Γ := Δ1) _)
        have hsum0 : Δ1 ⊢[PRAAx]
            rationalEq (add (entry u₂ (var 0)) (entry w₂ (var 0))) scalarZero :=
          Prf.impE (Prf.impE (by
            simpa only [Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq, subst_add,
              subst_entry, subst_scalarZero, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] using (h₂.wk.wk.allE (var 0) : Δ1 ⊢[PRAAx] _)) hj.wk.wk) Prf.hyp1
        have hcomb := rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr (rationalEq_of_eq hU_ij)
          (rationalEq_trans (rationalEq_of_eq hmul) (rationalEq_recode _)))) hsum0
        have hid := identityMat_off N₂ (var 1) (var 0) hi.wk.wk hj.wk.wk hne_ij
        exact rationalEq_trans hR.wk (rationalEq_trans hcomb (rationalEq_of_eq hid.eqSymm))
      · have hkN' : (neg (var 1 ≐ k₂) :: lt k₂ (var 0) :: Δ) ⊢[PRAAx] lt k₂ N₂ := hkN.wk
        have hU_ik := rowPivotElimMat_miss N₂ k₂ u₂ (var 1) k₂ hi.wk.wk hkN' Prf.hyp0 (.orI₁ Prf.hyp0)
        have hmul0 := rationalEq_mul_zero_left (b := entry w₂ (var 0)) (rationalEq_of_eq hU_ik)
        have hadd := add_rationalEq_zero_right (a := cell (rowPivotElimMat N₂ k₂ u₂) (var 1) (var 0)) hmul0
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · let Δe := ((var 1 ≐ var 0) :: neg (var 1 ≐ k₂) :: lt k₂ (var 0) :: Δ)
          have hU_ij : Δe ⊢[PRAAx] _ := rowPivotElimMat_diag N₂ k₂ u₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δe ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          have hid : Δe ⊢[PRAAx] _ := identityMat_diag N₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δe ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          exact rationalEq_trans hR.wk.wk (rationalEq_trans hadd.wk (rationalEq_of_eq (hU_ij.eqTrans hid.eqSymm)))
        · let Δn := (neg (var 1 ≐ var 0) :: neg (var 1 ≐ k₂) :: lt k₂ (var 0) :: Δ)
          have hU_ij : Δn ⊢[PRAAx] _ := rowPivotElimMat_miss N₂ k₂ u₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δn ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0 (.orI₁ Prf.hyp1)
          have hid : Δn ⊢[PRAAx] _ := identityMat_off N₂ (var 1) (var 0)
            (hi.wk.wk.wk : Δn ⊢[PRAAx] _) hj.wk.wk.wk Prf.hyp0
          exact rationalEq_trans hR.wk.wk (rationalEq_trans hadd.wk (rationalEq_of_eq (hU_ij.eqTrans hid.eqSymm)))
    · have hR := matMul_rowPivotElim_right_miss (rowPivotElimMat N₂ k₂ u₂) N₂ N₂ k₂ w₂ (var 1) (var 0)
        hi.wk hj.wk Prf.hyp0
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · let Δre := ((var 1 ≐ var 0) :: le (var 0) k₂ :: Δ)
        have hU : Δre ⊢[PRAAx] _ := rowPivotElimMat_diag N₂ k₂ u₂ (var 1) (var 0)
          (hi.wk.wk : Δre ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        have hid : Δre ⊢[PRAAx] _ := identityMat_diag N₂ (var 1) (var 0)
          (hi.wk.wk : Δre ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        exact rationalEq_trans hR.wk (rationalEq_of_eq (hU.eqTrans hid.eqSymm))
      · let Δrn := (neg (var 1 ≐ var 0) :: le (var 0) k₂ :: Δ)
        have hU : Δrn ⊢[PRAAx] _ := rowPivotElimMat_miss N₂ k₂ u₂ (var 1) (var 0)
          (hi.wk.wk : Δrn ⊢[PRAAx] _) hj.wk.wk Prf.hyp0 (.orI₂ Prf.hyp1)
        have hid : Δrn ⊢[PRAAx] _ := identityMat_off N₂ (var 1) (var 0)
          (hi.wk.wk : Δrn ⊢[PRAAx] _) hj.wk.wk Prf.hyp0
        exact rationalEq_trans hR.wk (rationalEq_of_eq (hU.eqTrans hid.eqSymm))
  simpa only [Δ, N₂, k₂, u₂, w₂, N₁, k₁, u₁, w₁, Syn.shift, subst_matMul, subst_rowPivotElimMat,
    subst_identityMat] using hmain

theorem unimodular_rowPivotElim (p N k v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (rowPivotElimMat N k v) (rowPivotElimMat N k (negVec N v)) N := by
  have hvNeg : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (negVec N v)) (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let v₁ := Syn.shift v
    let Δ := lt k₁ (var 0) :: lt (var 0) N₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime,
        subst_succ_eq_shift] using hp.shift.wk.wk
    have hv₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        lt (Syn.shift k₁) (var 0) ⟶ integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
      simpa only [p₁, N₁, k₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_integral,
        subst_entry, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
        subst_succ_eq_shift] using hv.shift
    have hall : Δ ⊢[PRAAx] lt (var 0) N₁ ⟶ lt k₁ (var 0) ⟶
        integral p₁ (entry v₁ (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using hv₁.wk.wk.allE (var 0)
    have hvi : Δ ⊢[PRAAx] integral p₁ (entry v₁ (var 0)) := .impE (.impE hall Prf.hyp1) Prf.hyp0
    have heq : Δ ⊢[PRAAx] entry (negVec N₁ v₁) (var 0) ≐ negative (entry v₁ (var 0)) :=
      negVec_at N₁ v₁ (var 0) Prf.hyp1
    have hret : Δ ⊢[PRAAx] integral p₁ (entry (negVec N₁ v₁) (var 0)) :=
      integral_congr (.eqRefl p₁) heq.eqSymm (integral_negative p₁ _ hp₁ hvi)
    simpa only [Δ, p₁, N₁, k₁, v₁, Syn.shift, subst_negVec] using hret
  have hcancel1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0))
        (entry (Syn.shift (negVec N v)) (var 0))) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let Δ := lt (Syn.shift k) (var 0) :: lt (var 0) N₁ :: Γ.map Fm.shift
    have he : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (entry (negVec N₁ v₁) (var 0)) ≐
        add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) :=
      add_congr (.eqRefl _) (negVec_at N₁ v₁ (var 0) Prf.hyp1)
    have hsub : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) ≐ scalarZero :=
      subtract_self (Γ := Δ) _
    simpa only [Δ, N₁, v₁, Syn.shift, subst_negVec] using rationalEq_of_eq (he.eqTrans hsub)
  have hcancel2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      rationalEq (add (entry (Syn.shift (negVec N v)) (var 0))
        (entry (Syn.shift v) (var 0))) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let Δ := lt (Syn.shift k) (var 0) :: lt (var 0) N₁ :: Γ.map Fm.shift
    have hneg := negVec_at (Γ := Δ) N₁ v₁ (var 0) Prf.hyp1
    have h1 : Δ ⊢[PRAAx] add (entry (negVec N₁ v₁) (var 0)) (entry v₁ (var 0)) ≐
        add (negative (entry v₁ (var 0))) (entry v₁ (var 0)) :=
      add_congr hneg (.eqRefl _)
    have h2 : Δ ⊢[PRAAx] add (negative (entry v₁ (var 0))) (entry v₁ (var 0)) ≐
        add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) :=
      add_commutative (Γ := Δ) _ _
    have h3 : Δ ⊢[PRAAx] add (entry v₁ (var 0)) (negative (entry v₁ (var 0))) ≐ scalarZero :=
      subtract_self (Γ := Δ) _
    simpa only [Δ, N₁, v₁, Syn.shift, subst_negVec] using rationalEq_of_eq (h1.eqTrans (h2.eqTrans h3))
  exact .andI (integralRect_rowPivotElimMat p N k v hp hv)
    (.andI (integralRect_rowPivotElimMat p N k (negVec N v) hp hvNeg)
      (.andI (matMul_rowPivotElim_cancel N k v (negVec N v) hcancel1)
        (matMul_rowPivotElim_cancel N k (negVec N v) v hcancel2)))

private def colElimVecBody : PTm 2 :=
  negative (divide (cell (fstT (var 1)) (var 0) (sndT (var 1)))
    (cell (fstT (var 1)) (sndT (var 1)) (sndT (var 1))))

/-- Column-`k` elimination vector `i ↦ -(B[i, k] / B[k, k])`. -/
def colElimVec (B k M : PTm n) : PTm n := sequence colElimVecBody M (pairT B k)

ipra_subst colElimVec [subst_sequence, subst_pairT]

theorem colElimVec_at (B k M i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] entry (colElimVec B k M) i ≐ negative (divide (cell B i k) (cell B k k)) := by
  refine (sequence_decode colElimVecBody hi).eqTrans ?_
  simp only [colElimVecBody, inst2, subst_negative, subst_divide, subst_cell, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact negative_congr (divide_congr
    (cell_congr (fst_pair B k) (.eqRefl i) (snd_pair B k))
    (cell_congr (fst_pair B k) (snd_pair B k) (snd_pair B k)))

private def rowElimVecBody : PTm 2 :=
  negative (divide (cell (fstT (var 1)) (sndT (var 1)) (var 0))
    (cell (fstT (var 1)) (sndT (var 1)) (sndT (var 1))))

/-- Row-`k` elimination vector `j ↦ -(B[k, j] / B[k, k])`. -/
def rowElimVec (B k N : PTm n) : PTm n := sequence rowElimVecBody N (pairT B k)

ipra_subst rowElimVec [subst_sequence, subst_pairT]

theorem rowElimVec_at (B k N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (rowElimVec B k N) j ≐ negative (divide (cell B k j) (cell B k k)) := by
  refine (sequence_decode rowElimVecBody hj).eqTrans ?_
  simp only [rowElimVecBody, inst2, subst_negative, subst_divide, subst_cell, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact negative_congr (divide_congr
    (cell_congr (fst_pair B k) (snd_pair B k) (.eqRefl j))
    (cell_congr (fst_pair B k) (snd_pair B k) (snd_pair B k)))

/-! ## Section 1B: 5-tuple state packing and one `p`-local Smith elimination step -/

/-- Pack 5-tuple state `(S, L, Linv, R, Rinv)`. -/
def packState (S L Linv R Rinv : PTm n) : PTm n :=
  pairT S (pairT L (pairT Linv (pairT R Rinv)))

def stS (st : PTm n) : PTm n := fstT st
def stL (st : PTm n) : PTm n := fstT (sndT st)
def stLinv (st : PTm n) : PTm n := fstT (sndT (sndT st))
def stR (st : PTm n) : PTm n := fstT (sndT (sndT (sndT st)))
def stRinv (st : PTm n) : PTm n := sndT (sndT (sndT (sndT st)))

ipra_subst packState [subst_pairT]
ipra_subst stS [subst_fstT]
ipra_subst stL [subst_fstT, subst_sndT]
ipra_subst stLinv [subst_fstT, subst_sndT]
ipra_subst stR [subst_fstT, subst_sndT]
ipra_subst stRinv [subst_sndT]

theorem stS_pack (S L Linv R Rinv : PTm n) : Γ ⊢[PRAAx] stS (packState S L Linv R Rinv) ≐ S :=
  fst_pair _ _

theorem stL_pack (S L Linv R Rinv : PTm n) : Γ ⊢[PRAAx] stL (packState S L Linv R Rinv) ≐ L :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem stLinv_pack (S L Linv R Rinv : PTm n) :
    Γ ⊢[PRAAx] stLinv (packState S L Linv R Rinv) ≐ Linv :=
  (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem stR_pack (S L Linv R Rinv : PTm n) : Γ ⊢[PRAAx] stR (packState S L Linv R Rinv) ≐ R :=
  (congrFst ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans
    (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem stRinv_pack (S L Linv R Rinv : PTm n) :
    Γ ⊢[PRAAx] stRinv (packState S L Linv R Rinv) ≐ Rinv :=
  (congrSnd ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans
    (snd_pair _ _))).eqTrans (snd_pair _ _)

private def nzBit (m : PTm n) : PTm n := PTm.monus one (PTm.monus one m)
ipra_subst nzBit [one]

private theorem nzBit_zero {m : PTm n} (h : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] nzBit m ≐ zero := by
  have e : Γ ⊢[PRAAx] PTm.monus one m ≐ one :=
    (congrMonus (.eqRefl one) h).eqTrans (ipra_monus_zero one)
  exact (congrMonus (.eqRefl one) e).eqTrans (monus_self one)

private theorem nzBit_pos {m : PTm n} (h : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] nzBit m ≐ one :=
  (congrMonus (.eqRefl one) h).eqTrans (ipra_monus_zero one)

/-- Trailing `(M - k) × (N - k)` submatrix of `S`. -/
def trailingSub (M N k S : PTm n) : PTm n :=
  subMat S k k (monus M k) (monus N k)

/-- Global pivot row offset in `[0, M - k)`. -/
def pivotRowOff (p M N k S : PTm n) : PTm n :=
  minValPivotRow (trailingSub M N k S) p (monus M k) (monus N k)

/-- Global pivot col offset in `[0, N - k)`. -/
def pivotColOff (p M N k S : PTm n) : PTm n :=
  minValPivotCol (trailingSub M N k S) p (monus M k) (monus N k)

/-- `0/1` indicator that `k < M`, `k < N`, and the trailing submatrix contains a nonzero entry. -/
def hasPivotBit (p M N k S : PTm n) : PTm n :=
  let sub := trailingSub M N k S
  let rOff := pivotRowOff p M N k S
  let cOff := pivotColOff p M N k S
  isLt k M * isLt k N * isLt rOff (monus M k) * isLt cOff (monus N k) *
    nzBit (zabs (numeratorOf (cell sub rOff cOff)))

ipra_subst trailingSub [subst_subMat, PTm.subst_monus]
ipra_subst pivotRowOff [subst_minValPivotRow, PTm.subst_monus]
ipra_subst pivotColOff [subst_minValPivotCol, PTm.subst_monus]
ipra_subst hasPivotBit [PTm.subst_mul, PTm.subst_monus]

private theorem hasPivotBit_one_of_entry (p M N k S r0 c0 : PTm n)
    (hkM : Γ ⊢[PRAAx] lt k M) (hkN : Γ ⊢[PRAAx] lt k N)
    (hr0k : Γ ⊢[PRAAx] le k r0) (hr0M : Γ ⊢[PRAAx] lt r0 M)
    (hc0k : Γ ⊢[PRAAx] le k c0) (hc0N : Γ ⊢[PRAAx] lt c0 N)
    (hnz : Γ ⊢[PRAAx] nonzero (cell S r0 c0)) :
    Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one := by
  let sub := trailingSub M N k S
  let r0Off := monus r0 k
  let c0Off := monus c0 k
  have hr0Off : Γ ⊢[PRAAx] lt r0Off (monus M k) := ipra_add_monus_lt hr0k hr0M
  have hc0Off : Γ ⊢[PRAAx] lt c0Off (monus N k) := ipra_add_monus_lt hc0k hc0N
  have hcell : Γ ⊢[PRAAx] cell sub r0Off c0Off ≐ cell S r0 c0 :=
    (subMat_at S k k (monus M k) (monus N k) r0Off c0Off hr0Off hc0Off).eqTrans
      (cell_congr (.eqRefl S) (LeanProofs.IPRA.eq_add_of_le hr0k).eqSymm
        (LeanProofs.IPRA.eq_add_of_le hc0k).eqSymm)
  have hsubNz : Γ ⊢[PRAAx] nonzero (cell sub r0Off c0Off) :=
    nonzero_of_rationalEq hnz (rationalEq_of_eq hcell)
  have mp := minValPivot_at sub p (monus M k) (monus N k) r0Off c0Off r0Off c0Off
    hr0Off hc0Off hsubNz hr0Off hc0Off
  have b1 : Γ ⊢[PRAAx] isLt k M ≐ one := isLt_of_lt hkM
  have b2 : Γ ⊢[PRAAx] isLt k N ≐ one := isLt_of_lt hkN
  have b3 : Γ ⊢[PRAAx] isLt (pivotRowOff p M N k S) (monus M k) ≐ one := isLt_of_lt mp.andE₁
  have b4 : Γ ⊢[PRAAx] isLt (pivotColOff p M N k S) (monus N k) ≐ one := isLt_of_lt mp.andE₂.andE₁
  have b5 : Γ ⊢[PRAAx] nzBit (zabs (numeratorOf (cell sub
      (pivotRowOff p M N k S) (pivotColOff p M N k S)))) ≐ one :=
    nzBit_pos mp.andE₂.andE₂.andE₁
  have b12 : Γ ⊢[PRAAx] isLt k M * isLt k N ≐ one := (congrMul b1 b2).eqTrans (one_mul one)
  have b123 : Γ ⊢[PRAAx] (isLt k M * isLt k N) * isLt (pivotRowOff p M N k S) (monus M k) ≐ one :=
    (congrMul b12 b3).eqTrans (one_mul one)
  have b1234 : Γ ⊢[PRAAx] ((isLt k M * isLt k N) * isLt (pivotRowOff p M N k S) (monus M k)) *
      isLt (pivotColOff p M N k S) (monus N k) ≐ one :=
    (congrMul b123 b4).eqTrans (one_mul one)
  exact (congrMul b1234 b5).eqTrans (one_mul one)

private theorem hasPivotBit_cases (p M N k S : PTm n) :
    Γ ⊢[PRAAx] (hasPivotBit p M N k S ≐ zero) ⋎ (hasPivotBit p M N k S ≐ one) := by
  let sub := trailingSub M N k S
  let rOff := pivotRowOff p M N k S
  let cOff := pivotColOff p M N k S
  have hnzCases : Γ ⊢[PRAAx] (nzBit (zabs (numeratorOf (cell sub rOff cOff))) ≐ zero) ⋎
      (nzBit (zabs (numeratorOf (cell sub rOff cOff))) ≐ one) :=
    .orE (zero_or_succ (zabs (numeratorOf (cell sub rOff cOff))))
      (.orI₁ (nzBit_zero Prf.hyp0)) (.orI₂ (nzBit_pos (Order.zero_lt_of_eq_succ Prf.hyp0)))
  refine .orE (isLt_cases k M) ?_ ?_
  · let Δ0 := ((isLt k M ≐ zero) :: Γ)
    have h0 : Δ0 ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
      have p2 : Δ0 ⊢[PRAAx] isLt k M * isLt k N ≐ zero :=
        (congrMul (Prf.hyp0 : Δ0 ⊢[PRAAx] _) (.eqRefl (isLt k N))).eqTrans (zero_mul _)
      have p3 := (congrMul p2 (.eqRefl (isLt rOff (monus M k)))).eqTrans (zero_mul _)
      have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
      exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
    exact .orI₁ h0
  · refine .orE (isLt_cases k N) ?_ ?_
    · let Δ1 := ((isLt k N ≐ zero) :: (isLt k M ≐ one) :: Γ)
      have h0 : Δ1 ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
        have p2 : Δ1 ⊢[PRAAx] isLt k M * isLt k N ≐ zero :=
          (congrMul (Prf.hyp1 : Δ1 ⊢[PRAAx] _) (Prf.hyp0 : Δ1 ⊢[PRAAx] _)).eqTrans (one_mul zero)
        have p3 := (congrMul p2 (.eqRefl (isLt rOff (monus M k)))).eqTrans (zero_mul _)
        have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
        exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
      exact .orI₁ h0
    · refine .orE (isLt_cases rOff (monus M k)) ?_ ?_
      · let Δ2 := ((isLt rOff (monus M k) ≐ zero) :: (isLt k N ≐ one) :: (isLt k M ≐ one) :: Γ)
        have h0 : Δ2 ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
          have p2 : Δ2 ⊢[PRAAx] isLt k M * isLt k N ≐ one :=
            (congrMul (Prf.hyp1.wk : Δ2 ⊢[PRAAx] _) (Prf.hyp1 : Δ2 ⊢[PRAAx] _)).eqTrans (one_mul one)
          have p3 : Δ2 ⊢[PRAAx] (isLt k M * isLt k N) * isLt rOff (monus M k) ≐ zero :=
            (congrMul p2 (Prf.hyp0 : Δ2 ⊢[PRAAx] _)).eqTrans (one_mul zero)
          have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
          exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
        exact .orI₁ h0
      · refine .orE (isLt_cases cOff (monus N k)) ?_ ?_
        · let Δ3 := ((isLt cOff (monus N k) ≐ zero) :: (isLt rOff (monus M k) ≐ one) ::
              (isLt k N ≐ one) :: (isLt k M ≐ one) :: Γ)
          have h0 : Δ3 ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
            have p2 : Δ3 ⊢[PRAAx] isLt k M * isLt k N ≐ one :=
              (congrMul (Prf.hyp1.wk.wk : Δ3 ⊢[PRAAx] _) (Prf.hyp1.wk : Δ3 ⊢[PRAAx] _)).eqTrans (one_mul one)
            have p3 := (congrMul p2 (Prf.hyp1 : Δ3 ⊢[PRAAx] _)).eqTrans (one_mul one)
            have p4 := (congrMul p3 (Prf.hyp0 : Δ3 ⊢[PRAAx] _)).eqTrans (one_mul zero)
            exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
          exact .orI₁ h0
        · refine .orE hnzCases.wk.wk.wk.wk ?_ ?_
          · let Δ4 := ((nzBit (zabs (numeratorOf (cell sub rOff cOff))) ≐ zero) ::
                (isLt cOff (monus N k) ≐ one) :: (isLt rOff (monus M k) ≐ one) ::
                (isLt k N ≐ one) :: (isLt k M ≐ one) :: Γ)
            have h0 : Δ4 ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
              have p2 : Δ4 ⊢[PRAAx] isLt k M * isLt k N ≐ one :=
                (congrMul (Prf.hyp1.wk.wk.wk : Δ4 ⊢[PRAAx] _) (Prf.hyp1.wk.wk : Δ4 ⊢[PRAAx] _)).eqTrans (one_mul one)
              have p3 := (congrMul p2 (Prf.hyp1.wk : Δ4 ⊢[PRAAx] _)).eqTrans (one_mul one)
              have p4 := (congrMul p3 (Prf.hyp1 : Δ4 ⊢[PRAAx] _)).eqTrans (one_mul one)
              exact (congrMul p4 (Prf.hyp0 : Δ4 ⊢[PRAAx] _)).eqTrans (one_mul zero)
            exact .orI₁ h0
          · let Δ5 := ((nzBit (zabs (numeratorOf (cell sub rOff cOff))) ≐ one) ::
                (isLt cOff (monus N k) ≐ one) :: (isLt rOff (monus M k) ≐ one) ::
                (isLt k N ≐ one) :: (isLt k M ≐ one) :: Γ)
            have h1 : Δ5 ⊢[PRAAx] hasPivotBit p M N k S ≐ one := by
              have p2 : Δ5 ⊢[PRAAx] isLt k M * isLt k N ≐ one :=
                (congrMul (Prf.hyp1.wk.wk.wk : Δ5 ⊢[PRAAx] _) (Prf.hyp1.wk.wk : Δ5 ⊢[PRAAx] _)).eqTrans (one_mul one)
              have p3 := (congrMul p2 (Prf.hyp1.wk : Δ5 ⊢[PRAAx] _)).eqTrans (one_mul one)
              have p4 := (congrMul p3 (Prf.hyp1 : Δ5 ⊢[PRAAx] _)).eqTrans (one_mul one)
              exact (congrMul p4 (Prf.hyp0 : Δ5 ⊢[PRAAx] _)).eqTrans (one_mul one)
            exact .orI₂ h1

private theorem hasPivotBit_one_elim (p M N k S : PTm n)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one) :
    Γ ⊢[PRAAx] lt k M ⋏ lt k N ⋏
      lt (pivotRowOff p M N k S) (monus M k) ⋏
      lt (pivotColOff p M N k S) (monus N k) ⋏
      nonzero (cell (trailingSub M N k S) (pivotRowOff p M N k S) (pivotColOff p M N k S)) := by
  let sub := trailingSub M N k S
  let rOff := pivotRowOff p M N k S
  let cOff := pivotColOff p M N k S
  have hkM : Γ ⊢[PRAAx] lt k M := by
    refine .orE (lt_or_le k M) Prf.hyp0 ?_
    have hz : (le M k :: Γ) ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
      have p2 := (congrMul (isLt_of_le (Prf.hyp0 : (le M k :: Γ) ⊢[PRAAx] _)) (.eqRefl (isLt k N))).eqTrans (zero_mul _)
      have p3 := (congrMul p2 (.eqRefl (isLt rOff (monus M k)))).eqTrans (zero_mul _)
      have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
      exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
    exact .botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans hz))
  have hkN : Γ ⊢[PRAAx] lt k N := by
    refine .orE (lt_or_le k N) Prf.hyp0 ?_
    have hz : (le N k :: Γ) ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
      have p2 := (congrMul (.eqRefl (isLt k M)) (isLt_of_le (Prf.hyp0 : (le N k :: Γ) ⊢[PRAAx] _))).eqTrans (mul_zero _)
      have p3 := (congrMul p2 (.eqRefl (isLt rOff (monus M k)))).eqTrans (zero_mul _)
      have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
      exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
    exact .botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans hz))
  have hrOff : Γ ⊢[PRAAx] lt rOff (monus M k) := by
    refine .orE (lt_or_le rOff (monus M k)) Prf.hyp0 ?_
    have hz : (le (monus M k) rOff :: Γ) ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
      have p3 := (congrMul (.eqRefl (isLt k M * isLt k N))
        (isLt_of_le (Prf.hyp0 : (le (monus M k) rOff :: Γ) ⊢[PRAAx] _))).eqTrans (mul_zero _)
      have p4 := (congrMul p3 (.eqRefl (isLt cOff (monus N k)))).eqTrans (zero_mul _)
      exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
    exact .botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans hz))
  have hcOff : Γ ⊢[PRAAx] lt cOff (monus N k) := by
    refine .orE (lt_or_le cOff (monus N k)) Prf.hyp0 ?_
    have hz : (le (monus N k) cOff :: Γ) ⊢[PRAAx] hasPivotBit p M N k S ≐ zero := by
      have p4 := (congrMul (.eqRefl ((isLt k M * isLt k N) * isLt rOff (monus M k)))
        (isLt_of_le (Prf.hyp0 : (le (monus N k) cOff :: Γ) ⊢[PRAAx] _))).eqTrans (mul_zero _)
      exact (congrMul p4 (.eqRefl _)).eqTrans (zero_mul _)
    exact .botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans hz))
  have hnz : Γ ⊢[PRAAx] nonzero (cell sub rOff cOff) := by
    refine .orE (zero_or_succ (zabs (numeratorOf (cell sub rOff cOff)))) ?_ ?_
    · have hz : ((zabs (numeratorOf (cell sub rOff cOff)) ≐ zero) :: Γ) ⊢[PRAAx]
          hasPivotBit p M N k S ≐ zero :=
        (congrMul (.eqRefl _) (nzBit_zero Prf.hyp0)).eqTrans (mul_zero _)
      exact .botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans hz))
    · exact Order.zero_lt_of_eq_succ Prf.hyp0
  exact .andI hkM (.andI hkN (.andI hrOff (.andI hcOff hnz)))

/-- Step permutation & elimination components (evaluated unconditionally on `S, L, Linv, R, Rinv`). -/
def smithSwapLeft (p M N k S : PTm n) : PTm n :=
  swapMat M k (k + pivotRowOff p M N k S)

def smithSwapRight (p M N k S : PTm n) : PTm n :=
  swapMat N k (k + pivotColOff p M N k S)

def smithAfterSwap (p M N k S : PTm n) : PTm n :=
  matMul (matMul (smithSwapLeft p M N k S) S M M N) (smithSwapRight p M N k S) M N N

def smithColElimV (p M N k S : PTm n) : PTm n :=
  colElimVec (smithAfterSwap p M N k S) k M

def smithColElimMat (p M N k S : PTm n) : PTm n :=
  colPivotElimMat M k (smithColElimV p M N k S)

def smithColElimMatInv (p M N k S : PTm n) : PTm n :=
  colPivotElimMat M k (negVec M (smithColElimV p M N k S))

def smithAfterCol (p M N k S : PTm n) : PTm n :=
  matMul (smithColElimMat p M N k S) (smithAfterSwap p M N k S) M M N

def smithRowElimV (p M N k S : PTm n) : PTm n :=
  rowElimVec (smithAfterSwap p M N k S) k N

def smithRowElimMat (p M N k S : PTm n) : PTm n :=
  rowPivotElimMat N k (smithRowElimV p M N k S)

def smithRowElimMatInv (p M N k S : PTm n) : PTm n :=
  rowPivotElimMat N k (negVec N (smithRowElimV p M N k S))

def smithNextS (p M N k S : PTm n) : PTm n :=
  matMul (smithAfterCol p M N k S) (smithRowElimMat p M N k S) M N N

def smithNextL (p M N k S L : PTm n) : PTm n :=
  matMul (smithColElimMat p M N k S) (matMul (smithSwapLeft p M N k S) L M M M) M M M

def smithNextLinv (p M N k S Linv : PTm n) : PTm n :=
  matMul (matMul Linv (smithSwapLeft p M N k S) M M M) (smithColElimMatInv p M N k S) M M M

def smithNextR (p M N k S R : PTm n) : PTm n :=
  matMul (matMul R (smithSwapRight p M N k S) N N N) (smithRowElimMat p M N k S) N N N

def smithNextRinv (p M N k S Rinv : PTm n) : PTm n :=
  matMul (smithRowElimMatInv p M N k S) (matMul (smithSwapRight p M N k S) Rinv N N N) N N N

ipra_subst smithSwapLeft [RationalElementaryMatrices.subst_swapMat, PTm.subst_add]
ipra_subst smithSwapRight [RationalElementaryMatrices.subst_swapMat, PTm.subst_add]
ipra_subst smithAfterSwap [subst_matMul]
ipra_subst smithColElimV
ipra_subst smithColElimMat
ipra_subst smithColElimMatInv
ipra_subst smithAfterCol [subst_matMul]
ipra_subst smithRowElimV
ipra_subst smithRowElimMat
ipra_subst smithRowElimMatInv
ipra_subst smithNextS [subst_matMul]
ipra_subst smithNextL [subst_matMul]
ipra_subst smithNextLinv [subst_matMul]
ipra_subst smithNextR [subst_matMul]
ipra_subst smithNextRinv [subst_matMul]

/-- One `p`-local Smith elimination step on packed state `st`. -/
def smithOneStep (p M N k st : PTm n) : PTm n :=
  let S := stS st
  condVal (hasPivotBit p M N k S)
    (packState
      (smithNextS p M N k S)
      (smithNextL p M N k S (stL st))
      (smithNextLinv p M N k S (stLinv st))
      (smithNextR p M N k S (stR st))
      (smithNextRinv p M N k S (stRinv st)))
    st

ipra_subst smithOneStep

theorem smithOneStep_congr {p p' M M' N N' k k' st st' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hst : Γ ⊢[PRAAx] st ≐ st') :
    Γ ⊢[PRAAx] smithOneStep p M N k st ≐ smithOneStep p' M' N' k' st' := by
  ipra_congr (smithOneStep (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hM, hN, hk, hst] using [subst_smithOneStep]

/-! ## Section 1C: Smith invariant and `smithOneStep_preserves` -/

/-- Off-diagonal entries in rows `< k` or columns `< k` are zero. -/
def smithPrefixZero (M N S k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      (lt (var 1) (Syn.shift (Syn.shift k)) ⋎ lt (var 0) (Syn.shift (Syn.shift k))) ⟶
      neg (var 1 ≐ var 0) ⟶
      rationalEq (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))

ipra_subst smithPrefixZero [Syn.subst_shift, Syn.shift_subst]

theorem smithPrefixZero_at {M N S k i j : PTm n}
    (h : Γ ⊢[PRAAx] smithPrefixZero M N S k)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hpref : Γ ⊢[PRAAx] lt i k ⋎ lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell S i j) scalarZero := by
  have h1 : Γ ⊢[PRAAx] lt i M ⟶ .all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift i) (Syn.shift k) ⋎ lt (var 0) (Syn.shift k)) ⟶
      neg (Syn.shift i ≐ var 0) ⟶
      rationalEq (cell (Syn.shift S) (Syn.shift i) (var 0)) scalarZero) := by
    simpa only [smithPrefixZero, Fm.subst_imp, Fm.subst_all, Fm.subst_or, subst_neg, Fm.subst_eq,
      subst_lt, RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one] using h.allE i
  have h2 := (Prf.impE h1 hi).allE j
  have h3 : Γ ⊢[PRAAx] lt j N ⟶ (lt i k ⋎ lt j k) ⟶ neg (i ≐ j) ⟶
      rationalEq (cell S i j) scalarZero := by
    simpa only [Fm.subst_imp, Fm.subst_or, subst_neg, Fm.subst_eq, subst_lt,
      RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2
  exact .impE (.impE (.impE h3 hj) hpref) hne

private theorem smithPrefixZero_intro (M N S k : PTm n)
    (h : let M₂ := Syn.shift (Syn.shift M)
      let N₂ := Syn.shift (Syn.shift N)
      let S₂ := Syn.shift (Syn.shift S)
      let k₂ := Syn.shift (Syn.shift k)
      let Δ := neg (var 1 ≐ var 0) :: (lt (var 1) k₂ ⋎ lt (var 0) k₂) ::
        lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      Δ ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero) :
    Γ ⊢[PRAAx] smithPrefixZero M N S k := by
  refine .allI (.impI (.allI (.impI (.impI (.impI ?_)))))
  simpa only [List.map_cons, List.map_map, Fm.shift, Function.comp_apply, subst_lt,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using h

/-- For every `t < k` and `t ≤ i < M`, `t ≤ j < N`, `S[t,t]` `p`-divides `S[i,j]`
(and if `S[t,t] ~ 0` then `S[i,j] ~ 0`). -/
def smithDivChain (p M N S k : PTm n) : Fm PTm n :=
  let s2 := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let s3 := fun (t : PTm n) => Syn.shift (s2 t)
  .all (lt (var 0) (Syn.shift k) ⟶
    .all (lt (var 0) (s2 M) ⟶
      .all (lt (var 0) (s3 N) ⟶
        le (var 2) (var 1) ⟶ le (var 2) (var 0) ⟶
          atLeast (s3 p) (value (s3 p) (cell (s3 S) (var 2) (var 2))) (cell (s3 S) (var 1) (var 0)) ⋏
          (rationalEq (cell (s3 S) (var 2) (var 2)) scalarZero ⟶
            rationalEq (cell (s3 S) (var 1) (var 0)) scalarZero))))

@[simp] theorem subst_smithDivChain {l : ℕ} (σ : Fin n → PTm l) (p M N S k : PTm n) :
    (smithDivChain p M N S k).subst σ =
      smithDivChain (Syn.subst σ p) (Syn.subst σ M) (Syn.subst σ N) (Syn.subst σ S) (Syn.subst σ k) := by
  simp only [smithDivChain, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt,
    subst_le, subst_atLeast, subst_value, RationalArgmin.subst_rationalEq, subst_cell,
    subst_scalarZero, Syn.subst_var, Syn.up_zero, up3_zero, up3_one, up3_two,
    RationalMatrixAlgebra.subst_up_shift, Fin.isValue]

theorem smithDivChain_at {p M N S k t i j : PTm n}
    (h : Γ ⊢[PRAAx] smithDivChain p M N S k)
    (ht : Γ ⊢[PRAAx] lt t k) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hti : Γ ⊢[PRAAx] le t i) (htj : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] atLeast p (value p (cell S t t)) (cell S i j) ⋏
      (rationalEq (cell S t t) scalarZero ⟶ rationalEq (cell S i j) scalarZero) := by
  have ha := h.allE t
  have ha' : Γ ⊢[PRAAx] lt t k ⟶ .all (lt (var 0) (Syn.shift M) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        le (Syn.shift (Syn.shift t)) (var 1) ⟶ le (Syn.shift (Syn.shift t)) (var 0) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (cell (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift t))))
            (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) ⋏
          (rationalEq (cell (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift t))
              (Syn.shift (Syn.shift t))) scalarZero ⟶
            rationalEq (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))) := by
    simpa only [smithDivChain, Fm.subst_imp, Fm.subst_all, Fm.subst_and, subst_lt, subst_le,
      subst_atLeast, subst_value, subst_cell, RationalArgmin.subst_rationalEq, subst_scalarZero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      up_inst_zero, up_inst_one, up2_inst_one, up2_inst_two] using ha
  have h1' := Prf.impE ha' ht
  have h2 := h1'.allE i
  have h2' : Γ ⊢[PRAAx] lt i M ⟶ .all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift t) (Syn.shift i) ⟶ le (Syn.shift t) (var 0) ⟶
        atLeast (Syn.shift p) (value (Syn.shift p) (cell (Syn.shift S) (Syn.shift t) (Syn.shift t)))
          (cell (Syn.shift S) (Syn.shift i) (var 0)) ⋏
        (rationalEq (cell (Syn.shift S) (Syn.shift t) (Syn.shift t)) scalarZero ⟶
          rationalEq (cell (Syn.shift S) (Syn.shift i) (var 0)) scalarZero)) := by
    simpa only [Fm.subst_imp, Fm.subst_all, Fm.subst_and, subst_lt, subst_le, subst_atLeast,
      subst_value, subst_cell, RationalArgmin.subst_rationalEq, subst_scalarZero, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one] using h2
  have h3 := (Prf.impE h2' hi).allE j
  have h3' : Γ ⊢[PRAAx] lt j N ⟶ le t i ⟶ le t j ⟶
      atLeast p (value p (cell S t t)) (cell S i j) ⋏
        (rationalEq (cell S t t) scalarZero ⟶ rationalEq (cell S i j) scalarZero) := by
    simpa only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_le, subst_atLeast, subst_value,
      subst_cell, RationalArgmin.subst_rationalEq, subst_scalarZero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h3
  exact .impE (.impE (.impE h3' hj) hti) htj

private theorem smithDivChain_intro (p M N S k : PTm n)
    (h : let s3 := fun (x : PTm n) => Syn.shift (Syn.shift (Syn.shift x))
      let Δ := le (var 2) (var 0) :: le (var 2) (var 1) :: lt (var 0) (s3 N) ::
        lt (var 1) (s3 M) :: lt (var 2) (s3 k) :: Γ.map (Fm.shift ∘ Fm.shift ∘ Fm.shift)
      Δ ⊢[PRAAx] atLeast (s3 p) (value (s3 p) (cell (s3 S) (var 2) (var 2))) (cell (s3 S) (var 1) (var 0)) ⋏
        (rationalEq (cell (s3 S) (var 2) (var 2)) scalarZero ⟶
          rationalEq (cell (s3 S) (var 1) (var 0)) scalarZero)) :
    Γ ⊢[PRAAx] smithDivChain p M N S k := by
  refine .allI (.impI (.allI (.impI (.allI (.impI (.impI (.impI ?_)))))))
  simpa only [List.map_cons, List.map_map, Function.comp_assoc, Fm.shift, Function.comp_apply,
    subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero, fin_succ_one] using h

/-- Componentwise Smith Normal Form invariant for `(S, L, Linv, R, Rinv)` at prefix step `k`. -/
def smithInvCore (p A M N S L Linv R Rinv k : PTm n) : Fm PTm n :=
  unimodular p L Linv M ⋏
  unimodular p R Rinv N ⋏
  integralRect p S M N ⋏
  matEq S (matMul (matMul L A M M N) R M N N) M N ⋏
  smithPrefixZero M N S k ⋏
  smithDivChain p M N S k

ipra_subst smithInvCore [subst_matMul]

/-- Packed Smith Normal Form invariant for `st = packState S L Linv R Rinv` at step `k`. -/
def smithInv (p A M N st k : PTm n) : Fm PTm n :=
  smithInvCore p A M N (stS st) (stL st) (stLinv st) (stR st) (stRinv st) k

ipra_subst smithInv

private theorem smithInvCore_congr {p A M N S S' L L' Linv Linv' R R' Rinv Rinv' k k' : PTm n}
    (hS : Γ ⊢[PRAAx] S ≐ S') (hL : Γ ⊢[PRAAx] L ≐ L') (hLinv : Γ ⊢[PRAAx] Linv ≐ Linv')
    (hR : Γ ⊢[PRAAx] R ≐ R') (hRinv : Γ ⊢[PRAAx] Rinv ≐ Rinv') (hk : Γ ⊢[PRAAx] k ≐ k')
    (h : Γ ⊢[PRAAx] smithInvCore p A M N S L Linv R Rinv k) :
    Γ ⊢[PRAAx] smithInvCore p A M N S' L' Linv' R' Rinv' k' := by
  ipra_eqSubsts
    (smithInvCore (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : Fm PTm 10)
    with [.eqRefl p, .eqRefl A, .eqRefl M, .eqRefl N, hS, hL, hLinv, hR, hRinv, hk] from h

theorem smithInv_zero (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] smithInv p A M N
      (packState A (identityMat M) (identityMat M) (identityMat N) (identityMat N)) zero := by
  have hc : Γ ⊢[PRAAx] smithInvCore p A M N A (identityMat M) (identityMat M)
      (identityMat N) (identityMat N) zero := by
    have hmEq : Γ ⊢[PRAAx] matEq A (matMul (matMul (identityMat M) A M M N) (identityMat N) M N N) M N := by
      have h1 : Γ ⊢[PRAAx] matEq (matMul (matMul (identityMat M) A M M N) (identityMat N) M N N)
          (matMul A (identityMat N) M N N) M N :=
        matMul_congr_left (identityMat N) M N N (matMul_id_left A M N)
      have h2 : Γ ⊢[PRAAx] matEq (matMul A (identityMat N) M N N) A M N := matMul_id_right A M N
      exact matEq_symm (matEq_trans h1 h2)
    have hpref : Γ ⊢[PRAAx] smithPrefixZero M N A zero := by
      refine smithPrefixZero_intro M N A zero ?_
      have hdisj : (neg (var 1 ≐ var 0) ::
          (lt (var 1) (Syn.shift (Syn.shift zero)) ⋎ lt (var 0) (Syn.shift (Syn.shift zero))) ::
          lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
          Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] lt (var 1) zero ⋎ lt (var 0) zero := by
        simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using Prf.hyp1
      exact .orE hdisj (lt_zero_absurd _ Prf.hyp0) (lt_zero_absurd _ Prf.hyp0)
    have hdiv : Γ ⊢[PRAAx] smithDivChain p M N A zero := by
      refine smithDivChain_intro p M N A zero ?_
      let Δz := (le (var 2) (var 0) :: le (var 2) (var 1) ::
          lt (var 0) (Syn.shift (Syn.shift (Syn.shift N))) ::
          lt (var 1) (Syn.shift (Syn.shift (Syn.shift M))) ::
          lt (var 2) (Syn.shift (Syn.shift (Syn.shift zero))) ::
          Γ.map (Fm.shift ∘ Fm.shift ∘ Fm.shift))
      have hlt0 : Δz ⊢[PRAAx] lt (var 2) zero := by
        simpa only [Δz, Syn.shift, ConciseIPRA.PTm.subst_zero] using
          (Prf.hyp1.wk.wk.wk : Δz ⊢[PRAAx] lt (var 2) (Syn.shift (Syn.shift (Syn.shift zero))))
      exact lt_zero_absurd _ hlt0
    exact .andI (unimodular_identity p M hp) (.andI (unimodular_identity p N hp)
      (.andI hA (.andI hmEq (.andI hpref hdiv))))
  exact smithInvCore_congr (stS_pack _ _ _ _ _).eqSymm (stL_pack _ _ _ _ _).eqSymm
    (stLinv_pack _ _ _ _ _).eqSymm (stR_pack _ _ _ _ _).eqSymm (stRinv_pack _ _ _ _ _).eqSymm
    (.eqRefl zero) hc

/-! ### Top-level helpers for the swap, column-elimination, and row-elimination stages -/

private theorem swapIdx_lt_preserves {k r i : PTm n}
    (hkr : Γ ⊢[PRAAx] le k r) (hik : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] swapIdx k r i ≐ i := by
  have hne1 : Γ ⊢[PRAAx] neg (i ≐ k) :=
    .impI (lt_irrefl i Fm.bot (lt_congr (.eqRefl i) Prf.hyp0.eqSymm hik.wk))
  have hne2 : Γ ⊢[PRAAx] neg (i ≐ r) :=
    .impI (lt_irrefl i Fm.bot (lt_congr (.eqRefl i) Prf.hyp0.eqSymm (lt_of_lt_of_le hik.wk hkr.wk)))
  exact swapIdx_other k r i hne1 hne2

private theorem swapIdx_ge_preserves {k r i : PTm n}
    (hkr : Γ ⊢[PRAAx] le k r) (hki : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] le k (swapIdx k r i) := by
  refine .orE (eq_or_ne i k) ?_ ?_
  · exact le_congr (.eqRefl k) (swapIdx_r k r i Prf.hyp0).eqSymm hkr.wk
  · refine .orE (eq_or_ne i r) ?_ ?_
    · exact le_congr (.eqRefl k) (swapIdx_s k r i Prf.hyp1 Prf.hyp0).eqSymm (le_refl k)
    · exact le_congr (.eqRefl k) (swapIdx_other k r i Prf.hyp1 Prf.hyp0).eqSymm hki.wk.wk

private theorem smithAfterSwap_cell (p M N k S i j : PTm n)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (smithAfterSwap p M N k S) i j)
      (cell S (swapIdx k (k + pivotRowOff p M N k S) i)
        (swapIdx k (k + pivotColOff p M N k S) j)) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  have hrM := ipra_lt_add_offset hkM he.andE₂.andE₂.andE₁
  have hcN := ipra_lt_add_offset hkN he.andE₂.andE₂.andE₂.andE₁
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hj' := swapIdx_lt k c j N hkN hcN hj
  have hR := matMul_swap_right (matMul (smithSwapLeft p M N k S) S M M N) M N k c i j hkN hcN hi hj
  have hL := matMul_swap_left S M N k r i (swapIdx k c j) hkM hrM hi hj'
  exact rationalEq_trans hR hL

private theorem smithAfterSwap_kk_nonzero (p M N k S : PTm n)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one) :
    Γ ⊢[PRAAx] nonzero (cell (smithAfterSwap p M N k S) k k) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  have hrOff := he.andE₂.andE₂.andE₁
  have hcOff := he.andE₂.andE₂.andE₂.andE₁
  have hnzSub := he.andE₂.andE₂.andE₂.andE₂
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hsub := subMat_at S k k (monus M k) (monus N k) (pivotRowOff p M N k S)
    (pivotColOff p M N k S) hrOff hcOff
  have hSrcNz := nonzero_of_rationalEq hnzSub (rationalEq_of_eq hsub.eqSymm)
  have hBkk := rationalEq_trans (smithAfterSwap_cell p M N k S k k h1 hkM hkN)
    (rationalEq_of_eq (cell_congr (.eqRefl S) (swapIdx_r k r k (.eqRefl k))
      (swapIdx_r k c k (.eqRefl k))))
  exact nonzero_of_rationalEq hSrcNz hBkk

private theorem smithAfterSwap_tail_min (p M N k S i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hki : Γ ⊢[PRAAx] le k i) (hi : Γ ⊢[PRAAx] lt i M)
    (hkj : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (value p (cell (smithAfterSwap p M N k S) k k))
      (cell (smithAfterSwap p M N k S) i j) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  have hrOff := he.andE₂.andE₂.andE₁
  have hcOff := he.andE₂.andE₂.andE₂.andE₁
  have hnzSub := he.andE₂.andE₂.andE₂.andE₂
  let sub := trailingSub M N k S
  let rOff := pivotRowOff p M N k S
  let cOff := pivotColOff p M N k S
  let r := k + rOff
  let c := k + cOff
  have hkr : Γ ⊢[PRAAx] le k r := ipra_le_add_right k rOff
  have hkc : Γ ⊢[PRAAx] le k c := ipra_le_add_right k cOff
  have hrM := ipra_lt_add_offset hkM hrOff
  have hcN := ipra_lt_add_offset hkN hcOff
  let i' := swapIdx k r i
  let j' := swapIdx k c j
  have hi'k : Γ ⊢[PRAAx] le k i' := swapIdx_ge_preserves hkr hki
  have hj'k : Γ ⊢[PRAAx] le k j' := swapIdx_ge_preserves hkc hkj
  have hi'M : Γ ⊢[PRAAx] lt i' M := swapIdx_lt k r i M hkM hrM hi
  have hj'N : Γ ⊢[PRAAx] lt j' N := swapIdx_lt k c j N hkN hcN hj
  have hio : Γ ⊢[PRAAx] lt (monus i' k) (monus M k) := ipra_add_monus_lt hi'k hi'M
  have hjo : Γ ⊢[PRAAx] lt (monus j' k) (monus N k) := ipra_add_monus_lt hj'k hj'N
  have mp := minValPivot_at sub p (monus M k) (monus N k) rOff cOff (monus i' k) (monus j' k)
    hrOff hcOff hnzSub hio hjo
  have hsubEq1 : Γ ⊢[PRAAx] cell sub rOff cOff ≐ cell S r c :=
    subMat_at S k k (monus M k) (monus N k) rOff cOff hrOff hcOff
  have hsubEq2 : Γ ⊢[PRAAx] cell sub (monus i' k) (monus j' k) ≐ cell S i' j' :=
    (subMat_at S k k (monus M k) (monus N k) (monus i' k) (monus j' k) hio hjo).eqTrans
      (cell_congr (.eqRefl S) (LeanProofs.IPRA.eq_add_of_le hi'k).eqSymm
        (LeanProofs.IPRA.eq_add_of_le hj'k).eqSymm)
  have hB_kk : Γ ⊢[PRAAx] rationalEq (cell (smithAfterSwap p M N k S) k k) (cell sub rOff cOff) :=
    rationalEq_trans (smithAfterSwap_cell p M N k S k k h1 hkM hkN)
      (rationalEq_of_eq ((cell_congr (.eqRefl S) (swapIdx_r k r k (.eqRefl k))
        (swapIdx_r k c k (.eqRefl k))).eqTrans hsubEq1.eqSymm))
  have hB_ij : Γ ⊢[PRAAx] rationalEq (cell (smithAfterSwap p M N k S) i j)
      (cell sub (monus i' k) (monus j' k)) :=
    rationalEq_trans (smithAfterSwap_cell p M N k S i j h1 hi hj) (rationalEq_of_eq hsubEq2.eqSymm)
  have hval := congr_value p (cell (smithAfterSwap p M N k S) k k) (cell sub rOff cOff) hp hnzSub hB_kk
  have hbd := atLeast_congr_bound hval.andE₂ mp.andE₂.andE₂.andE₂
  exact atLeast_congr_rationalEq hp hB_ij hbd

private theorem smithAfterSwap_int_at (p M N k S i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hInt : Γ ⊢[PRAAx] integralRect p S M N)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral p (cell (smithAfterSwap p M N k S) i j) := by
  have he := hasPivotBit_one_elim p M N k S h1
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hi' := swapIdx_lt k r i M he.andE₁ (ipra_lt_add_offset he.andE₁ he.andE₂.andE₂.andE₁) hi
  have hj' := swapIdx_lt k c j N he.andE₂.andE₁
    (ipra_lt_add_offset he.andE₂.andE₁ he.andE₂.andE₂.andE₂.andE₁) hj
  have hw := wellFormedRect_at (wellFormedRect_matMul
    (matMul (smithSwapLeft p M N k S) S M M N) (smithSwapRight p M N k S) M N N) hi hj
  exact integral_of_rationalEq hp hw (smithAfterSwap_cell p M N k S i j h1 hi hj)
    (integralRect_at hInt hi' hj')

private theorem smithAfterSwap_pref_zero (p M N k S i j : PTm n)
    (hPref : Γ ⊢[PRAAx] smithPrefixZero M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hpf : Γ ⊢[PRAAx] lt i k ⋎ lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (smithAfterSwap p M N k S) i j) scalarZero := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hkr : Γ ⊢[PRAAx] le k r := ipra_le_add_right k _
  have hkc : Γ ⊢[PRAAx] le k c := ipra_le_add_right k _
  have hrM := ipra_lt_add_offset hkM he.andE₂.andE₂.andE₁
  have hcN := ipra_lt_add_offset hkN he.andE₂.andE₂.andE₂.andE₁
  have hi' := swapIdx_lt k r i M hkM hrM hi
  have hj' := swapIdx_lt k c j N hkN hcN hj
  have hb := smithAfterSwap_cell p M N k S i j h1 hi hj
  refine .orE hpf ?_ ?_
  · let Δi := lt i k :: Γ
    have hik : Δi ⊢[PRAAx] lt i k := Prf.hyp0
    have hswi : Δi ⊢[PRAAx] swapIdx k r i ≐ i := swapIdx_lt_preserves hkr.wk hik
    have hne_ic : Δi ⊢[PRAAx] neg (i ≐ swapIdx k c j) := by
      refine .orE (lt_or_le j k) ?_ ?_
      · have hswj : (lt j k :: Δi) ⊢[PRAAx] swapIdx k c j ≐ j :=
          swapIdx_lt_preserves hkc.wk.wk (Prf.hyp0 : (lt j k :: Δi) ⊢[PRAAx] lt j k)
        exact .impI (.impE hne.wk.wk.wk (Prf.hyp0.eqTrans hswj.wk))
      · have hge : (le k j :: Δi) ⊢[PRAAx] le k (swapIdx k c j) :=
          swapIdx_ge_preserves hkc.wk.wk (Prf.hyp0 : (le k j :: Δi) ⊢[PRAAx] le k j)
        exact .impI (lt_irrefl i Fm.bot (lt_of_lt_of_le hik.wk.wk
          (le_congr (.eqRefl k) Prf.hyp0.eqSymm hge.wk)))
    have hS0 := smithPrefixZero_at hPref.wk hi.wk hj'.wk (.orI₁ hik) hne_ic
    exact rationalEq_trans hb.wk
      (rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl S) hswi (.eqRefl _))) hS0)
  · let Δj := lt j k :: Γ
    have hjk : Δj ⊢[PRAAx] lt j k := Prf.hyp0
    have hswj : Δj ⊢[PRAAx] swapIdx k c j ≐ j := swapIdx_lt_preserves hkc.wk hjk
    have hne_rj : Δj ⊢[PRAAx] neg (swapIdx k r i ≐ j) := by
      refine .orE (lt_or_le i k) ?_ ?_
      · have hswi : (lt i k :: Δj) ⊢[PRAAx] swapIdx k r i ≐ i :=
          swapIdx_lt_preserves hkr.wk.wk (Prf.hyp0 : (lt i k :: Δj) ⊢[PRAAx] lt i k)
        exact .impI (.impE hne.wk.wk.wk (hswi.wk.eqSymm.eqTrans Prf.hyp0))
      · have hge : (le k i :: Δj) ⊢[PRAAx] le k (swapIdx k r i) :=
          swapIdx_ge_preserves hkr.wk.wk (Prf.hyp0 : (le k i :: Δj) ⊢[PRAAx] le k i)
        exact .impI (lt_irrefl j Fm.bot (lt_of_lt_of_le hjk.wk.wk
          (le_congr (.eqRefl k) Prf.hyp0 hge.wk)))
    have hS0 := smithPrefixZero_at hPref.wk hi'.wk hj.wk (.orI₂ hjk) hne_rj
    exact rationalEq_trans hb.wk
      (rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl S) (.eqRefl _) hswj)) hS0)

private theorem smithAfterCol_int_at (p M N k S i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hInt : Γ ⊢[PRAAx] integralRect p S M N)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral p (cell (smithAfterCol p M N k S) i j) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  have hw := wellFormedRect_at (wellFormedRect_matMul (smithColElimMat p M N k S)
    (smithAfterSwap p M N k S) M M N) hi hj
  refine .orE (lt_or_le k i) ?_ ?_
  · let Δ := lt k i :: Γ
    have hCeq : Δ ⊢[PRAAx] _ := matMul_colPivotElim_left_hit (smithAfterSwap p M N k S) M N k
      (smithColElimV p M N k S) i j hkM.wk hi.wk hj.wk Prf.hyp0
    have hB_kk : Δ ⊢[PRAAx] nonzero (cell (smithAfterSwap p M N k S) k k) :=
      smithAfterSwap_kk_nonzero p M N k S (h1.wk : Δ ⊢[PRAAx] _)
    have hmin := smithAfterSwap_tail_min p M N k S i k hp.wk h1.wk (le_of_lt Prf.hyp0)
      hi.wk (le_refl k) hkN.wk
    have hv_i := integral_congr (.eqRefl p)
      (colElimVec_at (smithAfterSwap p M N k S) k M i hi.wk).eqSymm
      (integral_negative p _ hp.wk (integral_divide_of_le hp.wk hB_kk hmin))
    have hint := integral_add p _ _ hp.wk
      (smithAfterSwap_int_at p M N k S i j hp.wk hInt.wk h1.wk hi.wk hj.wk)
      (integral_multiply p _ _ hp.wk hv_i
        (smithAfterSwap_int_at p M N k S k j hp.wk hInt.wk h1.wk hkM.wk hj.wk))
    exact integral_of_rationalEq hp.wk hw.wk hCeq hint
  · have hCeq := matMul_colPivotElim_left_miss (smithAfterSwap p M N k S) M N k
      (smithColElimV p M N k S) i j hi.wk hj.wk Prf.hyp0
    exact integral_of_rationalEq hp.wk hw.wk hCeq
      (smithAfterSwap_int_at p M N k S i j hp.wk hInt.wk h1.wk hi.wk hj.wk)

private theorem smithAfterCol_zero_at (p M N k S i j : PTm n)
    (hPref : Γ ⊢[PRAAx] smithPrefixZero M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hpf_old : Γ ⊢[PRAAx] lt i k ⋎ lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (smithAfterCol p M N k S) i j) scalarZero := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  refine .orE (lt_or_le k i) ?_ ?_
  · let Δ := lt k i :: Γ
    have hCeq : Δ ⊢[PRAAx] _ := matMul_colPivotElim_left_hit (smithAfterSwap p M N k S) M N k
      (smithColElimV p M N k S) i j hkM.wk hi.wk hj.wk Prf.hyp0
    have hjlt : Δ ⊢[PRAAx] lt j k :=
      .orE hpf_old.wk (.botE _ (lt_irrefl k Fm.bot (ipra_lt_trans Prf.hyp0.wk Prf.hyp0))) Prf.hyp0
    have hne_kj : Δ ⊢[PRAAx] neg (k ≐ j) :=
      .impI (lt_irrefl j Fm.bot (lt_congr (.eqRefl j) Prf.hyp0 hjlt.wk))
    have hBij0 := smithAfterSwap_pref_zero p M N k S i j hPref.wk h1.wk hi.wk hj.wk
      (.orI₂ hjlt) hne.wk
    have hBkj0 := smithAfterSwap_pref_zero p M N k S k j hPref.wk h1.wk hkM.wk hj.wk
      (.orI₂ hjlt) hne_kj
    exact rationalEq_trans hCeq (rationalEq_add_zero_zero hBij0 (rationalEq_mul_zero_right hBkj0))
  · let Δ2 := le i k :: Γ
    have hCeq : Δ2 ⊢[PRAAx] _ := matMul_colPivotElim_left_miss (smithAfterSwap p M N k S) M N k
      (smithColElimV p M N k S) i j hi.wk hj.wk Prf.hyp0
    have hBij0 : Δ2 ⊢[PRAAx] _ := smithAfterSwap_pref_zero p M N k S i j (hPref.wk : Δ2 ⊢[PRAAx] _)
      h1.wk hi.wk hj.wk hpf_old.wk hne.wk
    exact rationalEq_trans hCeq hBij0

private theorem smithAfterCol_colk_zero (p M N k S i j : PTm n)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hki : Γ ⊢[PRAAx] lt k i) (hjk : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] rationalEq (cell (smithAfterCol p M N k S) i j) scalarZero := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hCeq := matMul_colPivotElim_left_hit (smithAfterSwap p M N k S) M N k
    (smithColElimV p M N k S) i j hkM hi hj hki
  have hB_kk := smithAfterSwap_kk_nonzero p M N k S h1
  let B := smithAfterSwap p M N k S
  have hv_eq := colElimVec_at B k M i hi
  have hB_kj := cell_congr (.eqRefl B) (.eqRefl k) hjk
  have hB_ij := cell_congr (.eqRefl B) (.eqRefl i) hjk
  have hcancel := rationalEq_add_neg_div_mul_left (cell B i k) (cell B k k) hB_kk
  have heq_comb := add_congr hB_ij (multiply_congr hv_eq hB_kj)
  exact rationalEq_trans hCeq (rationalEq_trans (rationalEq_of_eq heq_comb) hcancel)

private theorem smithNextS_int_at (p M N k S i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hInt : Γ ⊢[PRAAx] integralRect p S M N)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral p (cell (smithNextS p M N k S) i j) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  have hwS := wellFormedRect_at (wellFormedRect_matMul (smithAfterCol p M N k S)
    (smithRowElimMat p M N k S) M N N) hi hj
  refine .orE (lt_or_le k j) ?_ ?_
  · let Δ := lt k j :: Γ
    have hSeq : Δ ⊢[PRAAx] _ := matMul_rowPivotElim_right_hit (smithAfterCol p M N k S) M N k
      (smithRowElimV p M N k S) i j hkN.wk hi.wk hj.wk Prf.hyp0
    have hB_kk : Δ ⊢[PRAAx] nonzero (cell (smithAfterSwap p M N k S) k k) :=
      smithAfterSwap_kk_nonzero p M N k S (h1.wk : Δ ⊢[PRAAx] _)
    have hmin : Δ ⊢[PRAAx] _ := smithAfterSwap_tail_min p M N k S k j hp.wk h1.wk (le_refl k) hkM.wk
      (le_of_lt Prf.hyp0) hj.wk
    have hw_j : Δ ⊢[PRAAx] _ := integral_congr (.eqRefl p)
      (rowElimVec_at (smithAfterSwap p M N k S) k N j hj.wk).eqSymm
      (integral_negative p _ hp.wk (integral_divide_of_le hp.wk hB_kk hmin))
    have hC_ij : Δ ⊢[PRAAx] _ := smithAfterCol_int_at p M N k S i j (hp.wk : Δ ⊢[PRAAx] _)
      hInt.wk h1.wk hi.wk hj.wk
    have hC_ik : Δ ⊢[PRAAx] _ := smithAfterCol_int_at p M N k S i k (hp.wk : Δ ⊢[PRAAx] _)
      hInt.wk h1.wk hi.wk hkN.wk
    exact integral_of_rationalEq hp.wk hwS.wk hSeq
      (integral_add p _ _ hp.wk hC_ij (integral_multiply p _ _ hp.wk hC_ik hw_j))
  · let Δ2 := le j k :: Γ
    have hSeq : Δ2 ⊢[PRAAx] _ := matMul_rowPivotElim_right_miss (smithAfterCol p M N k S) M N k
      (smithRowElimV p M N k S) i j hi.wk hj.wk Prf.hyp0
    exact integral_of_rationalEq hp.wk hwS.wk hSeq
      (smithAfterCol_int_at p M N k S i j (hp.wk : Δ2 ⊢[PRAAx] _) hInt.wk h1.wk hi.wk hj.wk)

private theorem smithNextS_pref_zero (p M N k S i j : PTm n)
    (hPref : Γ ⊢[PRAAx] smithPrefixZero M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hpf : Γ ⊢[PRAAx] lt i (succ k) ⋎ lt j (succ k)) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (smithNextS p M N k S) i j) scalarZero := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkN := he.andE₂.andE₁
  let B := smithAfterSwap p M N k S
  let v := smithColElimV p M N k S
  let C := smithAfterCol p M N k S
  let w := smithRowElimV p M N k S
  refine .orE (lt_or_le k j) ?_ ?_
  · have hSeq := matMul_rowPivotElim_right_hit C M N k w i j hkN.wk hi.wk hj.wk Prf.hyp0
    refine .orE (lt_or_le i k) ?_ ?_
    · let Δ1 := lt i k :: lt k j :: Γ
      have hik1 : Δ1 ⊢[PRAAx] lt i k := Prf.hyp0
      have hC_ij0 : Δ1 ⊢[PRAAx] rationalEq (cell C i j) scalarZero :=
        smithAfterCol_zero_at p M N k S i j hPref.wk.wk h1.wk.wk hi.wk.wk hj.wk.wk
          (.orI₁ hik1) hne.wk.wk
      have hne_ik : Δ1 ⊢[PRAAx] neg (i ≐ k) :=
        .impI (lt_irrefl i Fm.bot (lt_congr (.eqRefl i) Prf.hyp0.eqSymm hik1.wk))
      have hC_ik0 : Δ1 ⊢[PRAAx] rationalEq (cell C i k) scalarZero :=
        smithAfterCol_zero_at p M N k S i k hPref.wk.wk h1.wk.wk hi.wk.wk hkN.wk.wk
          (.orI₁ hik1) hne_ik
      exact rationalEq_trans hSeq.wk (rationalEq_add_zero_zero hC_ij0 (rationalEq_mul_zero_left hC_ik0))
    · have hik_succ : (le k i :: lt k j :: Γ) ⊢[PRAAx] lt i (succ k) := by
        refine .orE hpf.wk.wk Prf.hyp0 ?_
        exact .botE _ (lt_irrefl k Fm.bot (lt_of_lt_of_le Prf.hyp1.wk (Order.le_of_lt_succ Prf.hyp0)))
      refine .orE (Order.lt_succ_cases hik_succ) ?_ ?_
      · exact .botE _ (lt_irrefl i Fm.bot (lt_of_lt_of_le Prf.hyp0 Prf.hyp1))
      · let Δik := ((i ≐ k) :: le k i :: lt k j :: Γ)
        have hik_le : Δik ⊢[PRAAx] le i k := le_congr Prf.hyp0.eqSymm (.eqRefl k) (le_refl k)
        have hC_ij := rationalEq_trans
          (matMul_colPivotElim_left_miss B M N k v i j hi.wk.wk.wk hj.wk.wk.wk hik_le)
          (rationalEq_of_eq (cell_congr (.eqRefl B) (Prf.hyp0 : Δik ⊢[PRAAx] i ≐ k) (.eqRefl j)))
        have hC_ik := rationalEq_trans
          (matMul_colPivotElim_left_miss B M N k v i k hi.wk.wk.wk hkN.wk.wk.wk hik_le)
          (rationalEq_of_eq (cell_congr (.eqRefl B) (Prf.hyp0 : Δik ⊢[PRAAx] i ≐ k) (.eqRefl k)))
        have hw_eq : Δik ⊢[PRAAx] _ := rowElimVec_at B k N j hj.wk.wk.wk
        have hmul := multiply_rationalEq_congr hC_ik (rationalEq_of_eq hw_eq)
        have hadd := add_rationalEq_congr hC_ij (rationalEq_of_eq hmul)
        have hcancel := rationalEq_add_mul_neg_div_right (cell B k j) (cell B k k)
          (smithAfterSwap_kk_nonzero p M N k S (h1.wk.wk.wk : Δik ⊢[PRAAx] _))
        exact rationalEq_trans hSeq.wk.wk (rationalEq_trans (rationalEq_of_eq hadd) hcancel)
  · have hSeq := matMul_rowPivotElim_right_miss C M N k w i j hi.wk hj.wk Prf.hyp0
    refine .orE (lt_or_le j k) ?_ ?_
    · let Δj := lt j k :: le j k :: Γ
      have hjk1 : Δj ⊢[PRAAx] lt j k := Prf.hyp0
      have hC_ij0 : Δj ⊢[PRAAx] rationalEq (cell C i j) scalarZero :=
        smithAfterCol_zero_at p M N k S i j hPref.wk.wk h1.wk.wk hi.wk.wk hj.wk.wk
          (.orI₂ hjk1) hne.wk.wk
      exact rationalEq_trans hSeq.wk hC_ij0
    · let Δjk := (le k j :: le j k :: Γ)
      have hj_eq : Δjk ⊢[PRAAx] j ≐ k := le_antisymm Prf.hyp1 Prf.hyp0
      have hne_ik : Δjk ⊢[PRAAx] neg (i ≐ k) :=
        .impI (.impE hne.wk.wk.wk (Prf.hyp0.eqTrans hj_eq.wk.eqSymm))
      refine .orE (lt_or_le i k) ?_ ?_
      · let Δi := lt i k :: Δjk
        have hik1 : Δi ⊢[PRAAx] lt i k := Prf.hyp0
        have hC_ij0 : Δi ⊢[PRAAx] rationalEq (cell C i j) scalarZero :=
          smithAfterCol_zero_at p M N k S i j hPref.wk.wk.wk h1.wk.wk.wk
            hi.wk.wk.wk hj.wk.wk.wk (.orI₁ hik1) hne.wk.wk.wk
        exact rationalEq_trans hSeq.wk.wk hC_ij0
      · refine .orE (eq_or_ne i k) ?_ ?_
        · exact .botE _ (.impE hne_ik.wk.wk Prf.hyp0)
        · let Δgt := neg (i ≐ k) :: le k i :: Δjk
          have hki : Δgt ⊢[PRAAx] lt k i :=
            .orE (lt_or_le k i) Prf.hyp0 (.botE _ (.impE Prf.hyp1 (le_antisymm Prf.hyp0 Prf.hyp1.wk)))
          have hC_ij0 : Δgt ⊢[PRAAx] rationalEq (cell C i j) scalarZero :=
            smithAfterCol_colk_zero p M N k S i j h1.wk.wk.wk.wk
              hi.wk.wk.wk.wk hj.wk.wk.wk.wk hki hj_eq.wk.wk
          exact rationalEq_trans hSeq.wk.wk.wk hC_ij0

private theorem smithAfterSwap_div_lt (p M N k S t a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hDiv : Γ ⊢[PRAAx] smithDivChain p M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (ht : Γ ⊢[PRAAx] lt t k) (hta : Γ ⊢[PRAAx] le t a) (haM : Γ ⊢[PRAAx] lt a M)
    (htb : Γ ⊢[PRAAx] le t b) (hbN : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] atLeast p (value p (cell S t t)) (cell (smithAfterSwap p M N k S) a b) ⋏
      (rationalEq (cell S t t) scalarZero ⟶
        rationalEq (cell (smithAfterSwap p M N k S) a b) scalarZero) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hkr : Γ ⊢[PRAAx] le k r := ipra_le_add_right k _
  have hkc : Γ ⊢[PRAAx] le k c := ipra_le_add_right k _
  have ha'M := swapIdx_lt k r a M hkM (ipra_lt_add_offset hkM he.andE₂.andE₂.andE₁) haM
  have hb'N := swapIdx_lt k c b N hkN (ipra_lt_add_offset hkN he.andE₂.andE₂.andE₂.andE₁) hbN
  have hta' : Γ ⊢[PRAAx] le t (swapIdx k r a) := by
    refine .orE (lt_or_le a k) ?_ ?_
    · have hak : (lt a k :: Γ) ⊢[PRAAx] lt a k := Prf.hyp0
      exact le_congr (.eqRefl t) (swapIdx_lt_preserves hkr.wk hak).eqSymm hta.wk
    · have hka : (le k a :: Γ) ⊢[PRAAx] le k a := Prf.hyp0
      exact le_trans (le_of_lt ht.wk) (swapIdx_ge_preserves hkr.wk hka)
  have htb' : Γ ⊢[PRAAx] le t (swapIdx k c b) := by
    refine .orE (lt_or_le b k) ?_ ?_
    · have hbk : (lt b k :: Γ) ⊢[PRAAx] lt b k := Prf.hyp0
      exact le_congr (.eqRefl t) (swapIdx_lt_preserves hkc.wk hbk).eqSymm htb.wk
    · have hkb : (le k b :: Γ) ⊢[PRAAx] le k b := Prf.hyp0
      exact le_trans (le_of_lt ht.wk) (swapIdx_ge_preserves hkc.wk hkb)
  have hdc := smithDivChain_at hDiv ht ha'M hb'N hta' htb'
  have hbc := smithAfterSwap_cell p M N k S a b h1 haM hbN
  exact .andI (atLeast_congr_rationalEq hp hbc hdc.andE₁)
    (.impI (rationalEq_trans hbc.wk (.impE hdc.andE₂.wk Prf.hyp0)))

private theorem smithAfterCol_div_lt (p M N k S t a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hDiv : Γ ⊢[PRAAx] smithDivChain p M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (ht : Γ ⊢[PRAAx] lt t k) (hta : Γ ⊢[PRAAx] le t a) (haM : Γ ⊢[PRAAx] lt a M)
    (htb : Γ ⊢[PRAAx] le t b) (hbN : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] atLeast p (value p (cell S t t)) (cell (smithAfterCol p M N k S) a b) ⋏
      (rationalEq (cell S t t) scalarZero ⟶
        rationalEq (cell (smithAfterCol p M N k S) a b) scalarZero) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  let B := smithAfterSwap p M N k S
  refine .orE (lt_or_le k a) ?_ ?_
  · let Δ := lt k a :: Γ
    have hCeq : Δ ⊢[PRAAx] _ := matMul_colPivotElim_left_hit B M N k (smithColElimV p M N k S) a b
      hkM.wk haM.wk hbN.wk Prf.hyp0
    have hd_ab : Δ ⊢[PRAAx] _ := smithAfterSwap_div_lt p M N k S t a b hp.wk hDiv.wk (h1.wk : Δ ⊢[PRAAx] _) ht.wk
      hta.wk haM.wk htb.wk hbN.wk
    have hd_kb : Δ ⊢[PRAAx] _ := smithAfterSwap_div_lt p M N k S t k b hp.wk hDiv.wk (h1.wk : Δ ⊢[PRAAx] _) ht.wk
      (le_of_lt ht.wk) hkM.wk htb.wk hbN.wk
    have hB_kk : Δ ⊢[PRAAx] nonzero (cell B k k) :=
      smithAfterSwap_kk_nonzero p M N k S (h1.wk : Δ ⊢[PRAAx] _)
    have hmin := smithAfterSwap_tail_min p M N k S a k hp.wk h1.wk (le_of_lt Prf.hyp0) haM.wk
      (le_refl k) hkN.wk
    have hv_int := atLeast_zero_of_integral hp.wk (integral_congr (.eqRefl p)
      (colElimVec_at B k M a haM.wk).eqSymm
      (integral_negative p _ hp.wk (integral_divide_of_le hp.wk hB_kk hmin)))
    have hz0 : Δ ⊢[PRAAx] (value p (cell S t t)).eq (ZT.ofNat zero + value p (cell S t t)) :=
      ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring)
    have hmul_bd := atLeast_congr_bound hz0 (atLeast_multiply hp.wk hv_int hd_kb.andE₁)
    have hadd_bd := atLeast_add hp.wk hd_ab.andE₁ hmul_bd
    refine .andI (atLeast_congr_rationalEq hp.wk hCeq hadd_bd) (.impI ?_)
    have hz1 := Prf.impE hd_ab.andE₂.wk Prf.hyp0
    have hz2 := Prf.impE hd_kb.andE₂.wk Prf.hyp0
    exact rationalEq_trans hCeq.wk (rationalEq_add_zero_zero hz1 (rationalEq_mul_zero_right hz2))
  · let Δ2 := le a k :: Γ
    have hCeq : Δ2 ⊢[PRAAx] _ := matMul_colPivotElim_left_miss B M N k (smithColElimV p M N k S) a b
      haM.wk hbN.wk Prf.hyp0
    have hd_ab : Δ2 ⊢[PRAAx] _ := smithAfterSwap_div_lt p M N k S t a b (hp.wk : Δ2 ⊢[PRAAx] _)
      hDiv.wk h1.wk ht.wk hta.wk haM.wk htb.wk hbN.wk
    exact .andI (atLeast_congr_rationalEq hp.wk hCeq hd_ab.andE₁)
      (.impI (rationalEq_trans hCeq.wk (.impE hd_ab.andE₂.wk Prf.hyp0)))

private theorem smithNextS_div_lt (p M N k S t i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hDiv : Γ ⊢[PRAAx] smithDivChain p M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (ht : Γ ⊢[PRAAx] lt t k) (hti : Γ ⊢[PRAAx] le t i) (hi : Γ ⊢[PRAAx] lt i M)
    (htj : Γ ⊢[PRAAx] le t j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (value p (cell (smithNextS p M N k S) t t))
        (cell (smithNextS p M N k S) i j) ⋏
      (rationalEq (cell (smithNextS p M N k S) t t) scalarZero ⟶
        rationalEq (cell (smithNextS p M N k S) i j) scalarZero) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  let B := smithAfterSwap p M N k S
  let v := smithColElimV p M N k S
  let C := smithAfterCol p M N k S
  let w := smithRowElimV p M N k S
  let NextS := smithNextS p M N k S
  let r := k + pivotRowOff p M N k S
  let c := k + pivotColOff p M N k S
  have hkr : Γ ⊢[PRAAx] le k r := ipra_le_add_right k _
  have hkc : Γ ⊢[PRAAx] le k c := ipra_le_add_right k _
  have htM : Γ ⊢[PRAAx] lt t M := ipra_lt_trans ht hkM
  have htN : Γ ⊢[PRAAx] lt t N := ipra_lt_trans ht hkN
  have hS'_tt : Γ ⊢[PRAAx] rationalEq (cell NextS t t) (cell S t t) := by
    have h1e := matMul_rowPivotElim_right_miss C M N k w t t htM htN (le_of_lt ht)
    have h2e := matMul_colPivotElim_left_miss B M N k v t t htM htN (le_of_lt ht)
    have h3e := smithAfterSwap_cell p M N k S t t h1 htM htN
    have h4e := rationalEq_of_eq (cell_congr (.eqRefl S)
      (swapIdx_lt_preserves hkr ht) (swapIdx_lt_preserves hkc ht))
    exact rationalEq_trans h1e (rationalEq_trans h2e (rationalEq_trans h3e h4e))
  have hd_Cij := smithAfterCol_div_lt p M N k S t i j hp hDiv h1 ht hti hi htj hj
  have hd_Cik := smithAfterCol_div_lt p M N k S t i k hp hDiv h1 ht hti hi (le_of_lt ht) hkN
  have hNext_div : Γ ⊢[PRAAx] atLeast p (value p (cell S t t)) (cell NextS i j) ⋏
      (rationalEq (cell S t t) scalarZero ⟶ rationalEq (cell NextS i j) scalarZero) := by
    refine .orE (lt_or_le k j) ?_ ?_
    · let Δ := lt k j :: Γ
      have hSeq : Δ ⊢[PRAAx] _ := matMul_rowPivotElim_right_hit C M N k w i j hkN.wk hi.wk hj.wk Prf.hyp0
      have hB_kk : Δ ⊢[PRAAx] nonzero (cell B k k) :=
        smithAfterSwap_kk_nonzero p M N k S (h1.wk : Δ ⊢[PRAAx] _)
      have hmin := smithAfterSwap_tail_min p M N k S k j hp.wk h1.wk (le_refl k) hkM.wk
        (le_of_lt Prf.hyp0) hj.wk
      have hw_int := atLeast_zero_of_integral hp.wk (integral_congr (.eqRefl p)
        (rowElimVec_at B k N j hj.wk).eqSymm
        (integral_negative p _ hp.wk (integral_divide_of_le hp.wk hB_kk hmin)))
      have hz0 : Δ ⊢[PRAAx] (value p (cell S t t)).eq (value p (cell S t t) + ZT.ofNat zero) :=
        ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring)
      have hmul_bd := atLeast_congr_bound hz0 (atLeast_multiply hp.wk hd_Cik.andE₁.wk hw_int)
      have hadd_bd := atLeast_add hp.wk hd_Cij.andE₁.wk hmul_bd
      refine .andI (atLeast_congr_rationalEq hp.wk hSeq hadd_bd) (.impI ?_)
      let Δ0 := rationalEq (cell S t t) scalarZero :: Δ
      have hz1 : Δ0 ⊢[PRAAx] _ := Prf.impE (hd_Cij.andE₂.wk.wk : Δ0 ⊢[PRAAx] _) Prf.hyp0
      have hz2 : Δ0 ⊢[PRAAx] _ := Prf.impE (hd_Cik.andE₂.wk.wk : Δ0 ⊢[PRAAx] _) Prf.hyp0
      exact rationalEq_trans hSeq.wk (rationalEq_add_zero_zero hz1 (rationalEq_mul_zero_left hz2))
    · let Δ2 := le j k :: Γ
      have hSeq : Δ2 ⊢[PRAAx] _ := matMul_rowPivotElim_right_miss C M N k w i j hi.wk hj.wk Prf.hyp0
      exact .andI (atLeast_congr_rationalEq (hp.wk : Δ2 ⊢[PRAAx] _) hSeq hd_Cij.andE₁.wk)
        (.impI (rationalEq_trans hSeq.wk (.impE hd_Cij.andE₂.wk.wk Prf.hyp0)))
  refine .andI ?_ (.impI (Prf.impE hNext_div.andE₂.wk (rationalEq_trans (rationalEq_symm hS'_tt.wk) Prf.hyp0)))
  refine .orE (zero_or_succ (zabs (numeratorOf (cell S t t)))) ?_ ?_
  · have hS0 := rationalEq_zero_of_zabs_eq_zero (Prf.hyp0 : ((zabs (numeratorOf (cell S t t)) ≐ zero) :: Γ) ⊢[PRAAx] _)
    exact atLeast_of_rationalEq_zero _ _ _ (Prf.impE hNext_div.andE₂.wk hS0)
  · exact atLeast_congr_bound
      (congr_value p (cell NextS t t) (cell S t t) hp.wk (Order.zero_lt_of_eq_succ Prf.hyp0) hS'_tt.wk).andE₂
      hNext_div.andE₁.wk

private theorem smithNextS_div_eq (p M N k S t i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hPref : Γ ⊢[PRAAx] smithPrefixZero M N S k)
    (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k S ≐ one)
    (htk : Γ ⊢[PRAAx] t ≐ k) (hti : Γ ⊢[PRAAx] le t i) (hi : Γ ⊢[PRAAx] lt i M)
    (htj : Γ ⊢[PRAAx] le t j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (value p (cell (smithNextS p M N k S) t t))
        (cell (smithNextS p M N k S) i j) ⋏
      (rationalEq (cell (smithNextS p M N k S) t t) scalarZero ⟶
        rationalEq (cell (smithNextS p M N k S) i j) scalarZero) := by
  have he := hasPivotBit_one_elim p M N k S h1
  have hkM := he.andE₁
  have hkN := he.andE₂.andE₁
  let B := smithAfterSwap p M N k S
  let v := smithColElimV p M N k S
  let C := smithAfterCol p M N k S
  let w := smithRowElimV p M N k S
  let NextS := smithNextS p M N k S
  have hki : Γ ⊢[PRAAx] le k i := le_congr htk (.eqRefl _) hti
  have hkj : Γ ⊢[PRAAx] le k j := le_congr htk (.eqRefl _) htj
  have hB_kk := smithAfterSwap_kk_nonzero p M N k S h1
  have hS'_kk : Γ ⊢[PRAAx] rationalEq (cell NextS k k) (cell B k k) :=
    rationalEq_trans (matMul_rowPivotElim_right_miss C M N k w k k hkM hkN (le_refl k))
      (matMul_colPivotElim_left_miss B M N k v k k hkM hkN (le_refl k))
  have hS'_tt : Γ ⊢[PRAAx] rationalEq (cell NextS t t) (cell B k k) :=
    rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl NextS) htk htk)) hS'_kk
  have hS'_tt_nz : Γ ⊢[PRAAx] nonzero (cell NextS t t) := nonzero_of_rationalEq hB_kk hS'_tt
  have hval_k := (congr_value p (cell NextS t t) (cell B k k) hp hB_kk hS'_tt).andE₂
  have hNotZero : Γ ⊢[PRAAx] rationalEq (cell NextS t t) scalarZero ⟶
      rationalEq (cell NextS i j) scalarZero :=
    .impI (.botE _ (RationalPrimeValuationOrder.not_nonzero_of_rationalEq_zero Prf.hyp0 hS'_tt_nz.wk))
  have hBdBase : Γ ⊢[PRAAx] atLeast p (value p (cell B k k)) (cell NextS i j) := by
    refine .orE (eq_or_ne i k) ?_ ?_
    · refine .orE (eq_or_ne j k) ?_ ?_
      · have hSame : ((j ≐ k) :: (i ≐ k) :: Γ) ⊢[PRAAx] rationalEq (cell NextS i j) (cell B k k) :=
          rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl NextS) Prf.hyp1 Prf.hyp0)) hS'_kk.wk.wk
        exact atLeast_congr_rationalEq hp.wk.wk hSame (.impI (zle_refl _))
      · have hne_ij : (neg (j ≐ k) :: (i ≐ k) :: Γ) ⊢[PRAAx] neg (i ≐ j) :=
          .impI (Prf.impE (Prf.hyp1 : ((i ≐ j) :: neg (j ≐ k) :: (i ≐ k) :: Γ) ⊢[PRAAx] neg (j ≐ k))
            (Prf.hyp0.eqSymm.eqTrans Prf.hyp1.wk))
        have hz := smithNextS_pref_zero p M N k S i j hPref.wk.wk h1.wk.wk hi.wk.wk hj.wk.wk
          (.orI₁ (Order.lt_succ_of_le (le_congr Prf.hyp1.eqSymm (.eqRefl _) (le_refl k)))) hne_ij
        exact atLeast_of_rationalEq_zero _ _ _ hz
    · have hki' : (neg (i ≐ k) :: Γ) ⊢[PRAAx] lt k i :=
        .orE (lt_or_le k i) Prf.hyp0 (.botE _ (.impE Prf.hyp1 (le_antisymm Prf.hyp0 hki.wk.wk)))
      refine .orE (eq_or_ne j k) ?_ ?_
      · have hne_ij : ((j ≐ k) :: neg (i ≐ k) :: Γ) ⊢[PRAAx] neg (i ≐ j) :=
          .impI (Prf.impE (Prf.hyp1 : ((j ≐ k) :: neg (i ≐ k) :: Γ) ⊢[PRAAx] neg (i ≐ k)).wk
            (Prf.hyp0.eqTrans (Prf.hyp1 : ((i ≐ j) :: (j ≐ k) :: neg (i ≐ k) :: Γ) ⊢[PRAAx] j ≐ k)))
        have hz := smithNextS_pref_zero p M N k S i j hPref.wk.wk h1.wk.wk hi.wk.wk hj.wk.wk
          (.orI₂ (Order.lt_succ_of_le (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl k)))) hne_ij
        exact atLeast_of_rationalEq_zero _ _ _ hz
      · let Δgt := neg (j ≐ k) :: neg (i ≐ k) :: Γ
        have hkj' : Δgt ⊢[PRAAx] lt k j :=
          .orE (lt_or_le k j) Prf.hyp0 (.botE _ (.impE Prf.hyp1 (le_antisymm Prf.hyp0 hkj.wk.wk.wk)))
        have hC_ik0 : Δgt ⊢[PRAAx] _ := smithAfterCol_colk_zero p M N k S i k
          (h1.wk.wk : Δgt ⊢[PRAAx] _) hi.wk.wk hkN.wk.wk hki'.wk (.eqRefl k)
        have hSeq : Δgt ⊢[PRAAx] _ := matMul_rowPivotElim_right_hit C M N k w i j
          (hkN.wk.wk : Δgt ⊢[PRAAx] _) hi.wk.wk hj.wk.wk hkj'
        have hSC := rationalEq_trans hSeq (add_rationalEq_zero_right (rationalEq_mul_zero_left hC_ik0))
        have hCeq : Δgt ⊢[PRAAx] _ := matMul_colPivotElim_left_hit B M N k v i j
          (hkM.wk.wk : Δgt ⊢[PRAAx] _) hi.wk.wk hj.wk.wk hki'.wk
        have hb_ij : Δgt ⊢[PRAAx] _ := smithAfterSwap_tail_min p M N k S i j
          (hp.wk.wk : Δgt ⊢[PRAAx] _) h1.wk.wk hki.wk.wk hi.wk.wk hkj.wk.wk hj.wk.wk
        have hb_kj : Δgt ⊢[PRAAx] _ := smithAfterSwap_tail_min p M N k S k j
          (hp.wk.wk : Δgt ⊢[PRAAx] _) h1.wk.wk (le_refl k) hkM.wk.wk hkj.wk.wk hj.wk.wk
        have hv_int : Δgt ⊢[PRAAx] _ := atLeast_zero_of_integral (hp.wk.wk : Δgt ⊢[PRAAx] _)
          (integral_congr (.eqRefl p)
            (colElimVec_at B k M i hi.wk.wk).eqSymm
            (integral_negative p _ hp.wk.wk (integral_divide_of_le hp.wk.wk hB_kk.wk.wk
              (smithAfterSwap_tail_min p M N k S i k hp.wk.wk h1.wk.wk hki.wk.wk hi.wk.wk
                (le_refl k) hkN.wk.wk))))
        have hz0 : Δgt ⊢[PRAAx] (value p (cell B k k)).eq (ZT.ofNat zero + value p (cell B k k)) :=
          ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring)
        have hmul_bd := atLeast_congr_bound hz0 (atLeast_multiply hp.wk.wk hv_int hb_kj)
        have hadd_bd := atLeast_add hp.wk.wk hb_ij hmul_bd
        exact atLeast_congr_rationalEq hp.wk.wk (rationalEq_trans hSC hCeq) hadd_bd
  exact .andI (atLeast_congr_bound hval_k hBdBase) hNotZero

private theorem smithOneStep_zero_branch (p A M N k st : PTm n)
    (_hp : Γ ⊢[PRAAx] prime p) (hkM : Γ ⊢[PRAAx] lt k M) (hkN : Γ ⊢[PRAAx] lt k N)
    (hz : Γ ⊢[PRAAx] hasPivotBit p M N k (stS st) ≐ zero)
    (hinv : Γ ⊢[PRAAx] smithInv p A M N st k) :
    Γ ⊢[PRAAx] smithInv p A M N (smithOneStep p M N k st) (succ k) := by
  let S := stS st
  have hL := hinv.andE₁
  have hR := hinv.andE₂.andE₁
  have hInt := hinv.andE₂.andE₂.andE₁
  have hFac := hinv.andE₂.andE₂.andE₂.andE₁
  have hPref := hinv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hDiv := hinv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hstepEq : Γ ⊢[PRAAx] smithOneStep p M N k st ≐ st := condVal_zero hz
  have hTailZero : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (p' M' N' k' S' i j : PTm m),
      (Δ ⊢[PRAAx] hasPivotBit p' M' N' k' S' ≐ zero) →
      (Δ ⊢[PRAAx] lt k' M') → (Δ ⊢[PRAAx] lt k' N') →
      (Δ ⊢[PRAAx] le k' i) → (Δ ⊢[PRAAx] lt i M') →
      (Δ ⊢[PRAAx] le k' j) → (Δ ⊢[PRAAx] lt j N') →
      (Δ ⊢[PRAAx] rationalEq (cell S' i j) scalarZero) :=
    fun {m} {Δ} p' M' N' k' S' i j hz' hkM' hkN' hik hi hjc hj => by
      refine rationalEq_zero_of_not_nonzero (.impI ?_)
      let Δ0 := nonzero (cell S' i j) :: Δ
      have hbit : Δ0 ⊢[PRAAx] hasPivotBit p' M' N' k' S' ≐ one :=
        hasPivotBit_one_of_entry p' M' N' k' S' i j (hkM'.wk : Δ0 ⊢[PRAAx] _) hkN'.wk hik.wk hi.wk
          hjc.wk hj.wk Prf.hyp0
      exact succ_ne_zero (hbit.eqSymm.eqTrans hz'.wk)
  have hPref' : Γ ⊢[PRAAx] smithPrefixZero M N S (succ k) := by
    refine smithPrefixZero_intro M N S (succ k) ?_
    let M₂ := Syn.shift (Syn.shift M)
    let N₂ := Syn.shift (Syn.shift N)
    let S₂ := Syn.shift (Syn.shift S)
    let k₂ := Syn.shift (Syn.shift k)
    let p₂ := Syn.shift (Syn.shift p)
    let Δ := neg (var 1 ≐ var 0) :: (lt (var 1) (succ k₂) ⋎ lt (var 0) (succ k₂)) ::
      lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hres : Δ ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero := by
      have hz₂ : Δ ⊢[PRAAx] hasPivotBit p₂ M₂ N₂ k₂ S₂ ≐ zero := by
        simpa only [Δ, p₂, M₂, N₂, S₂, k₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_eq,
          subst_hasPivotBit, ConciseIPRA.PTm.subst_zero, subst_succ_eq_shift] using
          hz.shift.shift.wk.wk.wk.wk
      have hkM₂ : Δ ⊢[PRAAx] lt k₂ M₂ := by
        simpa only [Δ, k₂, M₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
          subst_succ_eq_shift] using hkM.shift.shift.wk.wk.wk.wk
      have hkN₂ : Δ ⊢[PRAAx] lt k₂ N₂ := by
        simpa only [Δ, k₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
          subst_succ_eq_shift] using hkN.shift.shift.wk.wk.wk.wk
      have hP₂ : Δ ⊢[PRAAx] smithPrefixZero M₂ N₂ S₂ k₂ := by
        simpa only [Δ, M₂, N₂, S₂, k₂, Fm.shift, Function.comp_apply, List.map_map,
          subst_smithPrefixZero, subst_succ_eq_shift] using hPref.shift.shift.wk.wk.wk.wk
      have hi₂ : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1.wk.wk
      have hj₂ : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp1.wk
      have hpf₂ : Δ ⊢[PRAAx] lt (var 1) (succ k₂) ⋎ lt (var 0) (succ k₂) := Prf.hyp1
      have hne₂ : Δ ⊢[PRAAx] neg (var 1 ≐ var 0) := Prf.hyp0
      refine .orE hpf₂ ?_ ?_
      · refine .orE (Order.lt_succ_cases (Prf.hyp0 : (lt (var 1) (succ k₂) :: Δ) ⊢[PRAAx] _)) ?_ ?_
        · exact smithPrefixZero_at hP₂.wk.wk hi₂.wk.wk hj₂.wk.wk (.orI₁ Prf.hyp0) hne₂.wk.wk
        · refine .orE (lt_or_le (var 0) k₂) ?_ ?_
          · exact smithPrefixZero_at hP₂.wk.wk.wk hi₂.wk.wk.wk hj₂.wk.wk.wk
              (.orI₂ Prf.hyp0) hne₂.wk.wk.wk
          · exact hTailZero p₂ M₂ N₂ k₂ S₂ (var 1) (var 0) hz₂.wk.wk.wk hkM₂.wk.wk.wk hkN₂.wk.wk.wk
              (le_congr (.eqRefl _) Prf.hyp1.eqSymm (le_refl k₂)) hi₂.wk.wk.wk Prf.hyp0 hj₂.wk.wk.wk
      · refine .orE (Order.lt_succ_cases (Prf.hyp0 : (lt (var 0) (succ k₂) :: Δ) ⊢[PRAAx] _)) ?_ ?_
        · exact smithPrefixZero_at hP₂.wk.wk hi₂.wk.wk hj₂.wk.wk (.orI₂ Prf.hyp0) hne₂.wk.wk
        · refine .orE (lt_or_le (var 1) k₂) ?_ ?_
          · exact smithPrefixZero_at hP₂.wk.wk.wk hi₂.wk.wk.wk hj₂.wk.wk.wk
              (.orI₁ Prf.hyp0) hne₂.wk.wk.wk
          · exact hTailZero p₂ M₂ N₂ k₂ S₂ (var 1) (var 0) hz₂.wk.wk.wk hkM₂.wk.wk.wk hkN₂.wk.wk.wk
              Prf.hyp0 hi₂.wk.wk.wk (le_congr (.eqRefl _) Prf.hyp1.eqSymm (le_refl k₂)) hj₂.wk.wk.wk
    simpa only [Δ, M₂, N₂, S₂, k₂, Syn.shift, ConciseIPRA.PTm.subst_succ] using hres
  have hDiv' : Γ ⊢[PRAAx] smithDivChain p M N S (succ k) := by
    refine smithDivChain_intro p M N S (succ k) ?_
    let s3 := fun (x : PTm n) => Syn.shift (Syn.shift (Syn.shift x))
    let Δ := le (var 2) (var 0) :: le (var 2) (var 1) :: lt (var 0) (s3 N) ::
      lt (var 1) (s3 M) :: lt (var 2) (succ (s3 k)) ::
      Γ.map (Fm.shift ∘ Fm.shift ∘ Fm.shift)
    have hres : Δ ⊢[PRAAx] atLeast (s3 p) (value (s3 p) (cell (s3 S) (var 2) (var 2)))
          (cell (s3 S) (var 1) (var 0)) ⋏
        (rationalEq (cell (s3 S) (var 2) (var 2)) scalarZero ⟶
          rationalEq (cell (s3 S) (var 1) (var 0)) scalarZero) := by
      have hz₃ : Δ ⊢[PRAAx] hasPivotBit (s3 p) (s3 M) (s3 N) (s3 k) (s3 S) ≐ zero := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
          subst_hasPivotBit, ConciseIPRA.PTm.subst_zero, subst_succ_eq_shift] using
          hz.shift.shift.shift.wk.wk.wk.wk.wk
      have hkM₃ : Δ ⊢[PRAAx] lt (s3 k) (s3 M) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, subst_lt,
          subst_succ_eq_shift] using hkM.shift.shift.shift.wk.wk.wk.wk.wk
      have hkN₃ : Δ ⊢[PRAAx] lt (s3 k) (s3 N) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, subst_lt,
          subst_succ_eq_shift] using hkN.shift.shift.shift.wk.wk.wk.wk.wk
      have hD₃ : Δ ⊢[PRAAx] smithDivChain (s3 p) (s3 M) (s3 N) (s3 S) (s3 k) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, subst_smithDivChain,
          subst_succ_eq_shift] using hDiv.shift.shift.shift.wk.wk.wk.wk.wk
      have ht₃ : Δ ⊢[PRAAx] lt (var 2) (succ (s3 k)) := Prf.hyp1.wk.wk.wk
      have hi₃ : Δ ⊢[PRAAx] lt (var 1) (s3 M) := Prf.hyp1.wk.wk
      have hj₃ : Δ ⊢[PRAAx] lt (var 0) (s3 N) := Prf.hyp1.wk
      have hti₃ : Δ ⊢[PRAAx] le (var 2) (var 1) := Prf.hyp1
      have htj₃ : Δ ⊢[PRAAx] le (var 2) (var 0) := Prf.hyp0
      refine .orE (Order.lt_succ_cases ht₃) ?_ ?_
      · exact smithDivChain_at hD₃.wk Prf.hyp0 hi₃.wk hj₃.wk hti₃.wk htj₃.wk
      · have hzij : ((var 2 ≐ s3 k) :: Δ) ⊢[PRAAx] rationalEq (cell (s3 S) (var 1) (var 0)) scalarZero :=
          hTailZero (s3 p) (s3 M) (s3 N) (s3 k) (s3 S) (var 1) (var 0) hz₃.wk hkM₃.wk hkN₃.wk
            (le_congr Prf.hyp0 (.eqRefl _) hti₃.wk) hi₃.wk
            (le_congr Prf.hyp0 (.eqRefl _) htj₃.wk) hj₃.wk
        exact .andI (atLeast_of_rationalEq_zero _ _ _ hzij) (.impI hzij.wk)
    simpa only [Δ, s3, Syn.shift, ConciseIPRA.PTm.subst_succ] using hres
  have hcore : Γ ⊢[PRAAx] smithInvCore p A M N S (stL st) (stLinv st) (stR st) (stRinv st) (succ k) :=
    .andI hL (.andI hR (.andI hInt (.andI hFac (.andI hPref' hDiv'))))
  exact smithInvCore_congr (congrFst hstepEq.eqSymm)
    (congrFst (congrSnd hstepEq.eqSymm))
    (congrFst (congrSnd (congrSnd hstepEq.eqSymm)))
    (congrFst (congrSnd (congrSnd (congrSnd hstepEq.eqSymm))))
    (congrSnd (congrSnd (congrSnd (congrSnd hstepEq.eqSymm)))) (.eqRefl (succ k)) hcore

private theorem smithOneStep_one_branch (p A M N k st : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] hasPivotBit p M N k (stS st) ≐ one)
    (hinv : Γ ⊢[PRAAx] smithInv p A M N st k) :
    Γ ⊢[PRAAx] smithInv p A M N (smithOneStep p M N k st) (succ k) := by
  let S := stS st
  let L := stL st
  let Linv := stLinv st
  let R := stR st
  let Rinv := stRinv st
  have hL := hinv.andE₁
  have hR := hinv.andE₂.andE₁
  have hInt := hinv.andE₂.andE₂.andE₁
  have hFac := hinv.andE₂.andE₂.andE₂.andE₁
  have hPref := hinv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hDiv := hinv.andE₂.andE₂.andE₂.andE₂.andE₂
  have helim := hasPivotBit_one_elim p M N k S h1
  have hkM : Γ ⊢[PRAAx] lt k M := helim.andE₁
  have hkN : Γ ⊢[PRAAx] lt k N := helim.andE₂.andE₁
  have hrM : Γ ⊢[PRAAx] lt (k + pivotRowOff p M N k S) M :=
    ipra_lt_add_offset hkM helim.andE₂.andE₂.andE₁
  have hcN : Γ ⊢[PRAAx] lt (k + pivotColOff p M N k S) N :=
    ipra_lt_add_offset hkN helim.andE₂.andE₂.andE₂.andE₁
  let PL := smithSwapLeft p M N k S
  let PR := smithSwapRight p M N k S
  let B := smithAfterSwap p M N k S
  let v := smithColElimV p M N k S
  let EL := smithColElimMat p M N k S
  let ELinv := smithColElimMatInv p M N k S
  let C := smithAfterCol p M N k S
  let w := smithRowElimV p M N k S
  let ER := smithRowElimMat p M N k S
  let ERinv := smithRowElimMatInv p M N k S
  let S' := smithNextS p M N k S
  let L' := smithNextL p M N k S L
  let Linv' := smithNextLinv p M N k S Linv
  let R' := smithNextR p M N k S R
  let Rinv' := smithNextRinv p M N k S Rinv
  have hStep : Γ ⊢[PRAAx] smithOneStep p M N k st ≐ packState S' L' Linv' R' Rinv' :=
    condVal_one h1
  have hv_int : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let S₁ := Syn.shift S
    let i : PTm (n + 1) := var 0
    let Δ := lt k₁ i :: lt i M₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime,
        subst_succ_eq_shift] using hp.shift.wk.wk
    have h1₁ : Δ ⊢[PRAAx] hasPivotBit p₁ M₁ N₁ k₁ S₁ ≐ one := by
      simpa only [Δ, p₁, M₁, N₁, k₁, S₁, Fm.shift, Fm.subst_eq, subst_hasPivotBit,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        subst_succ_eq_shift] using h1.shift.wk.wk
    have he₁ := hasPivotBit_one_elim p₁ M₁ N₁ k₁ S₁ h1₁
    have hB_kk := smithAfterSwap_kk_nonzero p₁ M₁ N₁ k₁ S₁ h1₁
    have hmin := smithAfterSwap_tail_min p₁ M₁ N₁ k₁ S₁ i k₁ hp₁ h1₁
      (le_of_lt Prf.hyp0) Prf.hyp1 (le_refl k₁) he₁.andE₂.andE₁
    have hret := integral_congr (.eqRefl p₁)
      (colElimVec_at (smithAfterSwap p₁ M₁ N₁ k₁ S₁) k₁ M₁ i Prf.hyp1).eqSymm
      (integral_negative p₁ _ hp₁ (integral_divide_of_le hp₁ hB_kk hmin))
    have hret' : Δ ⊢[PRAAx] integral p₁ (entry (smithColElimV p₁ M₁ N₁ k₁ S₁) (var 0)) := hret
    simpa only [Δ, p₁, M₁, N₁, k₁, S₁, i, v, Syn.shift, subst_smithColElimV] using hret'
  have hw_int : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift w) (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let k₁ := Syn.shift k
    let S₁ := Syn.shift S
    let j : PTm (n + 1) := var 0
    let Δ := lt k₁ j :: lt j N₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime,
        subst_succ_eq_shift] using hp.shift.wk.wk
    have h1₁ : Δ ⊢[PRAAx] hasPivotBit p₁ M₁ N₁ k₁ S₁ ≐ one := by
      simpa only [Δ, p₁, M₁, N₁, k₁, S₁, Fm.shift, Fm.subst_eq, subst_hasPivotBit,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        subst_succ_eq_shift] using h1.shift.wk.wk
    have he₁ := hasPivotBit_one_elim p₁ M₁ N₁ k₁ S₁ h1₁
    have hB_kk := smithAfterSwap_kk_nonzero p₁ M₁ N₁ k₁ S₁ h1₁
    have hmin := smithAfterSwap_tail_min p₁ M₁ N₁ k₁ S₁ k₁ j hp₁ h1₁
      (le_refl k₁) he₁.andE₁ (le_of_lt Prf.hyp0) Prf.hyp1
    have hret := integral_congr (.eqRefl p₁)
      (rowElimVec_at (smithAfterSwap p₁ M₁ N₁ k₁ S₁) k₁ N₁ j Prf.hyp1).eqSymm
      (integral_negative p₁ _ hp₁ (integral_divide_of_le hp₁ hB_kk hmin))
    have hret' : Δ ⊢[PRAAx] integral p₁ (entry (smithRowElimV p₁ M₁ N₁ k₁ S₁) (var 0)) := hret
    simpa only [Δ, p₁, M₁, N₁, k₁, S₁, j, w, Syn.shift, subst_smithRowElimV] using hret'
  have hL' : Γ ⊢[PRAAx] unimodular p L' Linv' M :=
    unimodular_comp p EL ELinv (matMul PL L M M M) (matMul Linv PL M M M) M hp
      (unimodular_colPivotElim p M k v hp hv_int)
      (unimodular_comp p PL PL L Linv M hp (unimodular_swap p M k _ hp hkM hrM) hL)
  have hR' : Γ ⊢[PRAAx] unimodular p R' Rinv' N :=
    unimodular_comp p (matMul R PR N N N) (matMul PR Rinv N N N) ER ERinv N hp
      (unimodular_comp p R Rinv PR PR N hp hR (unimodular_swap p N k _ hp hkN hcN))
      (unimodular_rowPivotElim p N k w hp hw_int)
  have hFac' : Γ ⊢[PRAAx] matEq S' (matMul (matMul L' A M M N) R' M N N) M N := by
    let LA := matMul L A M M N
    have h1eq : Γ ⊢[PRAAx] matEq (matMul PL S M M N) (matMul PL (matMul LA R M N N) M M N) M N :=
      matMul_congr_right PL M M N hFac
    have h2eq : Γ ⊢[PRAAx] matEq (matMul PL S M M N)
        (matMul (matMul (matMul PL L M M M) A M M N) R M N N) M N :=
      matEq_trans h1eq (matEq_trans (matEq_symm (matMul_assoc PL LA R M M N N))
        (matMul_congr_left R M N N (matEq_symm (matMul_assoc PL L A M M M N))))
    have h3eq : Γ ⊢[PRAAx] matEq B
        (matMul (matMul (matMul PL L M M M) A M M N) (matMul R PR N N N) M N N) M N :=
      matEq_trans (matMul_congr_left PR M N N h2eq)
        (matMul_assoc (matMul (matMul PL L M M M) A M M N) R PR M N N N)
    have h4eq : Γ ⊢[PRAAx] matEq C
        (matMul (matMul L' A M M N) (matMul R PR N N N) M N N) M N :=
      matEq_trans (matMul_congr_right EL M M N h3eq)
        (matEq_trans (matEq_symm (matMul_assoc EL (matMul (matMul PL L M M M) A M M N)
          (matMul R PR N N N) M M N N))
          (matMul_congr_left (matMul R PR N N N) M N N
            (matEq_symm (matMul_assoc EL (matMul PL L M M M) A M M M N))))
    exact matEq_trans (matMul_congr_left ER M N N h4eq)
      (matMul_assoc (matMul L' A M M N) (matMul R PR N N N) ER M N N N)
  have hInt' : Γ ⊢[PRAAx] integralRect p S' M N := by
    refine integralRect_intro p S' M N ?_
    let s2 := fun (x : PTm n) => Syn.shift (Syn.shift x)
    let Δ := lt (var 0) (s2 N) :: lt (var 1) (s2 M) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime (s2 p) := by
      simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply,
        AnalyticNumberTheory.Fermat.subst_prime, subst_succ_eq_shift] using hp.shift.shift.wk.wk
    have hI₂ : Δ ⊢[PRAAx] integralRect (s2 p) (s2 S) (s2 M) (s2 N) := by
      simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
        subst_succ_eq_shift] using hInt.shift.shift.wk.wk
    have h1₂ : Δ ⊢[PRAAx] hasPivotBit (s2 p) (s2 M) (s2 N) (s2 k) (s2 S) ≐ one := by
      simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
        subst_hasPivotBit, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        subst_succ_eq_shift] using h1.shift.shift.wk.wk
    have hres := smithNextS_int_at (s2 p) (s2 M) (s2 N) (s2 k) (s2 S) (var 1) (var 0) hp₂ hI₂ h1₂
      Prf.hyp1 Prf.hyp0
    simpa only [Δ, s2, S', subst_smithNextS, Syn.shift] using hres
  have hPref' : Γ ⊢[PRAAx] smithPrefixZero M N S' (succ k) := by
    refine smithPrefixZero_intro M N S' (succ k) ?_
    let s2 := fun (x : PTm n) => Syn.shift (Syn.shift x)
    let Δ := neg (var 1 ≐ var 0) :: (lt (var 1) (succ (s2 k)) ⋎ lt (var 0) (succ (s2 k))) ::
      lt (var 0) (s2 N) :: lt (var 1) (s2 M) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hres : Δ ⊢[PRAAx] rationalEq (cell (smithNextS (s2 p) (s2 M) (s2 N) (s2 k) (s2 S))
        (var 1) (var 0)) scalarZero := by
      have hP₂ : Δ ⊢[PRAAx] smithPrefixZero (s2 M) (s2 N) (s2 S) (s2 k) := by
        simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_smithPrefixZero,
          subst_succ_eq_shift] using hPref.shift.shift.wk.wk.wk.wk
      have h1₂ : Δ ⊢[PRAAx] hasPivotBit (s2 p) (s2 M) (s2 N) (s2 k) (s2 S) ≐ one := by
        simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
          subst_hasPivotBit, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          subst_succ_eq_shift] using h1.shift.shift.wk.wk.wk.wk
      exact smithNextS_pref_zero (s2 p) (s2 M) (s2 N) (s2 k) (s2 S) (var 1) (var 0) hP₂ h1₂
        Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0
    simpa only [Δ, s2, S', subst_smithNextS, Syn.shift, ConciseIPRA.PTm.subst_succ] using hres
  have hDiv' : Γ ⊢[PRAAx] smithDivChain p M N S' (succ k) := by
    refine smithDivChain_intro p M N S' (succ k) ?_
    let s3 := fun (x : PTm n) => Syn.shift (Syn.shift (Syn.shift x))
    let Δ := le (var 2) (var 0) :: le (var 2) (var 1) :: lt (var 0) (s3 N) ::
      lt (var 1) (s3 M) :: lt (var 2) (succ (s3 k)) ::
      Γ.map (Fm.shift ∘ Fm.shift ∘ Fm.shift)
    have hres : Δ ⊢[PRAAx] atLeast (s3 p) (value (s3 p) (cell (smithNextS (s3 p) (s3 M) (s3 N) (s3 k) (s3 S)) (var 2) (var 2)))
          (cell (smithNextS (s3 p) (s3 M) (s3 N) (s3 k) (s3 S)) (var 1) (var 0)) ⋏
        (rationalEq (cell (smithNextS (s3 p) (s3 M) (s3 N) (s3 k) (s3 S)) (var 2) (var 2)) scalarZero ⟶
          rationalEq (cell (smithNextS (s3 p) (s3 M) (s3 N) (s3 k) (s3 S)) (var 1) (var 0)) scalarZero) := by
      have hp₃ : Δ ⊢[PRAAx] prime (s3 p) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply,
          AnalyticNumberTheory.Fermat.subst_prime, subst_succ_eq_shift] using
          hp.shift.shift.shift.wk.wk.wk.wk.wk
      have hP₃ : Δ ⊢[PRAAx] smithPrefixZero (s3 M) (s3 N) (s3 S) (s3 k) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, subst_smithPrefixZero,
          subst_succ_eq_shift] using hPref.shift.shift.shift.wk.wk.wk.wk.wk
      have hD₃ : Δ ⊢[PRAAx] smithDivChain (s3 p) (s3 M) (s3 N) (s3 S) (s3 k) := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply, subst_smithDivChain,
          subst_succ_eq_shift] using hDiv.shift.shift.shift.wk.wk.wk.wk.wk
      have h1₃ : Δ ⊢[PRAAx] hasPivotBit (s3 p) (s3 M) (s3 N) (s3 k) (s3 S) ≐ one := by
        simpa only [Δ, s3, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_eq, subst_hasPivotBit, one, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero, subst_succ_eq_shift] using
          h1.shift.shift.shift.wk.wk.wk.wk.wk
      have ht₃ : Δ ⊢[PRAAx] lt (var 2) (succ (s3 k)) := Prf.hyp1.wk.wk.wk
      have hi₃ : Δ ⊢[PRAAx] lt (var 1) (s3 M) := Prf.hyp1.wk.wk
      have hj₃ : Δ ⊢[PRAAx] lt (var 0) (s3 N) := Prf.hyp1.wk
      have hti₃ : Δ ⊢[PRAAx] le (var 2) (var 1) := Prf.hyp1
      have htj₃ : Δ ⊢[PRAAx] le (var 2) (var 0) := Prf.hyp0
      exact .orE (Order.lt_succ_cases ht₃)
        (smithNextS_div_lt (s3 p) (s3 M) (s3 N) (s3 k) (s3 S) (var 2) (var 1) (var 0)
          hp₃.wk hD₃.wk h1₃.wk Prf.hyp0 hti₃.wk hi₃.wk htj₃.wk hj₃.wk)
        (smithNextS_div_eq (s3 p) (s3 M) (s3 N) (s3 k) (s3 S) (var 2) (var 1) (var 0)
          hp₃.wk hP₃.wk h1₃.wk Prf.hyp0 hti₃.wk hi₃.wk htj₃.wk hj₃.wk)
    simpa only [Δ, s3, S', subst_smithNextS, Syn.shift, ConciseIPRA.PTm.subst_succ] using hres
  have hcore : Γ ⊢[PRAAx] smithInvCore p A M N S' L' Linv' R' Rinv' (succ k) :=
    .andI hL' (.andI hR' (.andI hInt' (.andI hFac' (.andI hPref' hDiv'))))
  exact smithInvCore_congr
    ((stS_pack S' L' Linv' R' Rinv').eqSymm.eqTrans (congrFst hStep.eqSymm))
    ((stL_pack S' L' Linv' R' Rinv').eqSymm.eqTrans (congrFst (congrSnd hStep.eqSymm)))
    ((stLinv_pack S' L' Linv' R' Rinv').eqSymm.eqTrans (congrFst (congrSnd (congrSnd hStep.eqSymm))))
    ((stR_pack S' L' Linv' R' Rinv').eqSymm.eqTrans (congrFst (congrSnd (congrSnd (congrSnd hStep.eqSymm)))))
    ((stRinv_pack S' L' Linv' R' Rinv').eqSymm.eqTrans (congrSnd (congrSnd (congrSnd (congrSnd hStep.eqSymm)))))
    (.eqRefl (succ k)) hcore

/-- Main step theorem: for any `k < M` and `k < N`, one `p`-local Smith step advances
the Smith invariant from `k` to `succ k`. -/
theorem smithOneStep_preserves (p A M N k st : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkM : Γ ⊢[PRAAx] lt k M) (hkN : Γ ⊢[PRAAx] lt k N)
    (hinv : Γ ⊢[PRAAx] smithInv p A M N st k) :
    Γ ⊢[PRAAx] smithInv p A M N (smithOneStep p M N k st) (succ k) :=
  .orE (hasPivotBit_cases p M N k (stS st))
    (smithOneStep_zero_branch p A M N k st hp.wk hkM.wk hkN.wk Prf.hyp0 hinv.wk)
    (smithOneStep_one_branch p A M N k st hp.wk Prf.hyp0 hinv.wk)

#print axioms colPivotElimMat_at
#print axioms unimodular_colPivotElim
#print axioms rowPivotElimMat_at
#print axioms unimodular_rowPivotElim
#print axioms smithOneStep_congr
#print axioms smithInv_zero
#print axioms smithOneStep_preserves

end LeanProofs.IPRA.Analysis.RationalPivotElimination
