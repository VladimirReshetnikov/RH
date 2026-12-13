import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedKroneckerDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Coded Cyclotomic Gram Inverses and Conductor Discriminant Coprimality

Constructs coded integer matrices $A_p = p I_{p-1} - J_{p-1}$, $B_p = I_{p-1} + J_{p-1}$,
their $(p \times (p-1))$ Gram frames, prime-power tensor blocks
$C_{p,e} = (p^e I_{p^e}) \otimes A_p$ and $G_{p,e} = I_{p^e} \otimes B_p$, and the iterated
Kronecker conductor matrix via `rec2` and bounded QF induction (`ipra_binduct_upto`),
discharging the discriminant coprimality guard for arbitrary prime-power conductors,
ordinary conductors $2^{a+1} 3^{b+1} \cdot 5 \cdot 7 \cdot 11$, and the room-guarded
tower conductor $18480 \cdot (3 \cdot 3^e \cdot 2^s)$.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner (qzero qadd qmul canonical canonical_congr
  subst_qzero subst_qadd subst_qmul qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qadd_congr qmul_congr
  qmul_zero_left qmul_zero_right qzero_add subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical subst_qnegative)
open GaussianRationalConjugation (point point_congr point_zero point_one subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_zero_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul subst_naturalPoint)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts
  signed_zero signed_one signed_add signed_neg signed_canonical subst_signed)
open GaussianRationalFiberVandermonde (table table_lookup subst_table delta subst_delta
  delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at deltaBody deltaSum
  delta_body_at sum_delta_canonical matrixProduct product_lookup subst_scalarData
  subst_matrixProduct)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual subst_scalarDet
  scalar_cell_at subst_scalarCellsEqual subst_scalarRowEqual)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup subst_diagonal weight_upper)
open GaussianRationalValueEquality (valueEqual value_equal_of_code value_equal_refl
  value_equal_trans subst_valueEqual)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint subst_gram)
open TerminalRowWeightedGram (weightedGram)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard conductor tower_conductor
  tower_totient degree_totient power_product)
open SpreadCodedKroneckerDeterminant (scalarCellsEqual_refl isIntCell integerRow integerCells
  isIntCell_congr isIntCell_signed isIntCell_qzero isIntCell_qone isIntCell_qnegative
  isIntCell_qadd isIntCell_qmul isIntCell_natural integerCells_at detPos detNeg detDisc
  kron isKron kron_isKron kron_read isKron_at integerCells_of_isKron
  scalarCellsEqual_of_isKron matrixProduct_of_isKron gram_kron matrixProduct_kron_diagonal
  block_kron_discriminant_coprime subst_isIntCell subst_integerRow subst_integerCells
  subst_kron subst_isKron subst_detPos subst_detNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Diagonal / Identity Building Blocks & Scalar Sum Helpers -/

def idMat (t : PTm n) : PTm n := diagonal qone t t
def scaleDiag (t : PTm n) : PTm n := diagonal (naturalPoint t) t t

ipra_subst idMat [subst_diagonal, subst_qone]
ipra_subst scaleDiag [subst_diagonal, subst_naturalPoint]

private theorem natural_signed (a : PTm n) : Γ ⊢[PRAAx] naturalPoint a ≐ signed a zero := by
  ipra_induct a using [subst_naturalPoint, subst_signed]
  · exact natural_point_zero.eqTrans signed_zero.eqSymm
  · ipra_step [ih] using [subst_naturalPoint, subst_signed]
    ipra_rw [succ_eq_add_one (var 0 : PTm (n + 1))] using [subst_signed, subst_naturalPoint]
    exact (natural_point_add (var 0) one).eqSymm.eqTrans
      ((qadd_congr ih (natural_point_one.eqTrans signed_one.eqSymm)).eqTrans
        ((signed_add _ _ _ _).eqTrans (signed_congr (by ipra_ring))))

private theorem natural_point_canonical (a : PTm n) :
    Γ ⊢[PRAAx] canonical (naturalPoint a) :=
  canonical_congr (natural_signed a) (signed_canonical a zero)

private theorem qmul_one_left (q : PTm n) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qmul qone q ≐ q :=
  (qmul_commutative _ _).eqTrans (qmul_one_right q hq)

private theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h] using [subst_qnegative]

private theorem diagonal_congr_scalar {c1 c2 m : PTm n} (h : Γ ⊢[PRAAx] c1 ≐ c2) :
    Γ ⊢[PRAAx] diagonal c1 m m ≐ diagonal c2 m m := by
  ipra_congr (diagonal (var 0) (var 1) (var 1) : PTm 2) with [h, .eqRefl m] using [subst_diagonal]

private theorem cell_congr_mat {A1 A2 i j : PTm n} (hA : Γ ⊢[PRAAx] A1 ≐ A2) :
    Γ ⊢[PRAAx] cell A1 i j ≐ cell A2 i j := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [hA, .eqRefl i, .eqRefl j]
    using [subst_cell]

private theorem integerCells_congr {A1 A2 m1 m2 : PTm n}
    (hA : Γ ⊢[PRAAx] A1 ≐ A2) (hm : Γ ⊢[PRAAx] m1 ≐ m2)
    (h : Γ ⊢[PRAAx] integerCells A1 m1) : Γ ⊢[PRAAx] integerCells A2 m2 := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hA, hm, h] using [subst_isIntCell, subst_cell, subst_integerCells]
  exact isIntCell_congr (cell_congr_mat hA)
    (integerCells_at h (lt_congr (.eqRefl _) hm.eqSymm hi) (lt_congr (.eqRefl _) hm.eqSymm hj))

private theorem scalarCellsEqual_congr_right {A B1 B2 m : PTm n}
    (hB : Γ ⊢[PRAAx] B1 ≐ B2) (h : Γ ⊢[PRAAx] scalarCellsEqual A B1 m) :
    Γ ⊢[PRAAx] scalarCellsEqual A B2 m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [hB, h] using [subst_valueEqual, subst_cell, subst_scalarCellsEqual]
  exact value_equal_trans _ _ _ (scalar_cell_at _ _ _ _ _ h hi hj)
    (value_equal_of_code (cell_congr_mat hB))

private theorem scalarCellsEqual_congr {A1 A2 B1 B2 m1 m2 : PTm n}
    (hA : Γ ⊢[PRAAx] A1 ≐ A2) (hB : Γ ⊢[PRAAx] B1 ≐ B2) (hm : Γ ⊢[PRAAx] m1 ≐ m2)
    (h : Γ ⊢[PRAAx] scalarCellsEqual A1 B1 m1) : Γ ⊢[PRAAx] scalarCellsEqual A2 B2 m2 := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [hA, hB, hm, h] using [subst_valueEqual, subst_cell, subst_scalarCellsEqual]
  have hi' := lt_congr (.eqRefl _) hm.eqSymm hi
  have hj' := lt_congr (.eqRefl _) hm.eqSymm hj
  exact value_equal_trans _ _ _ (value_equal_of_code (cell_congr_mat hA.eqSymm))
    (value_equal_trans _ _ _ (scalar_cell_at _ _ _ _ _ h hi' hj')
      (value_equal_of_code (cell_congr_mat hB)))

theorem isIntCell_delta (a b : PTm n) : Γ ⊢[PRAAx] isIntCell (delta a b) := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact isIntCell_congr (delta_equal _ _ Prf.hyp0).eqSymm isIntCell_qone
  · exact isIntCell_congr (delta_unequal _ _ Prf.hyp0).eqSymm isIntCell_qzero

theorem integerCells_diagonal {c m : PTm n} (hc : Γ ⊢[PRAAx] isIntCell c) :
    Γ ⊢[PRAAx] integerCells (diagonal c m m) m := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hc] using [subst_isIntCell, subst_cell, subst_diagonal]
  let c' := Syn.shift (Syn.shift c)
  let m' := Syn.shift (Syn.shift m)
  have hCell := (diagonal_lookup c' m' m' (var 1) (var 0) hi hj).eqTrans
    (qmul_congr (.eqRefl _) (weight_upper c' m' (var 1) hi))
  exact isIntCell_congr hCell.eqSymm (isIntCell_qmul (isIntCell_delta _ _) hc)

theorem integerCells_idMat (t : PTm n) : Γ ⊢[PRAAx] integerCells (idMat t) t :=
  integerCells_diagonal isIntCell_qone

theorem integerCells_scaleDiag (t : PTm n) : Γ ⊢[PRAAx] integerCells (scaleDiag t) t :=
  integerCells_diagonal (isIntCell_natural t)

theorem point_delta (a b : PTm n) : Γ ⊢[PRAAx] point (delta a b) ≐ delta a b := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact (point_congr (delta_equal _ _ Prf.hyp0)).eqTrans
      (point_one.eqTrans (delta_equal _ _ Prf.hyp0).eqSymm)
  · exact (point_congr (delta_unequal _ _ Prf.hyp0)).eqTrans
      (point_zero.eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm)

theorem delta_symm_eq (a b : PTm n) : Γ ⊢[PRAAx] delta a b ≐ delta b a := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans (delta_equal _ _ Prf.hyp0.eqSymm).eqSymm
  · exact (delta_unequal _ _ Prf.hyp0).eqTrans
      (delta_unequal _ _ (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))).eqSymm

private theorem deltaDF_at (k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (delta (var 1) (var 0) : PTm 2) k x ≐ delta x k := by
  simp only [inst2, subst_delta, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem idMat_gram_sum {t i j : PTm n} (hi : Γ ⊢[PRAAx] lt i t)
    (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody t
        (scalarData (adjoint (idMat t) t t) (idMat t) i j) ≐
      deltaSum (delta (var 1) (var 0) : PTm 2) t j i := by
  let dF : PTm 2 := delta (var 1) (var 0)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ t _ _ ?_
  ipra_enter [hk] with [hi, hj] using [dF, subst_inst2, subst_pairT, subst_scalarData,
    subst_adjoint, subst_idMat, subst_delta]
  let t3 := Syn.shift t
  let i3 := Syn.shift i
  let j3 := Syn.shift j
  have hD1 := (diagonal_lookup qone t3 t3 (var 0) i3 hk hi).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper qone t3 (var 0) hk)).eqTrans
      (qmul_one_right _ (delta_canonical _ _)))
  have hD2 := (diagonal_lookup qone t3 t3 (var 0) j3 hk hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper qone t3 (var 0) hk)).eqTrans
      (qmul_one_right _ (delta_canonical _ _)))
  have hAdj := (adjoint_at (idMat t3) t3 t3 (var 0) i3 hk hi).eqTrans
    ((point_congr hD1).eqTrans ((point_delta (var 0) i3).eqTrans (delta_symm_eq (var 0) i3)))
  have hTerm := (scalar_body_at (adjoint (idMat t3) t3 t3) (idMat t3) i3 j3 (var 0)).eqTrans
    ((qmul_congr hAdj hD2).eqTrans
      ((qmul_commutative _ _).eqTrans
        ((qmul_congr (delta_symm_eq (var 0) j3) (.eqRefl _)).eqTrans
          (qmul_congr (.eqRefl _) (deltaDF_at (var 0) i3).eqSymm))))
  exact hTerm.eqTrans (delta_body_at dF j3 (var 0) i3).eqSymm

theorem idMat_gram (t : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (idMat t) (gram (idMat t) t t) t := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] using [subst_cell, subst_idMat, subst_gram]
  let t' := Syn.shift (Syn.shift t)
  have hId := (diagonal_lookup qone t' t' (var 1) (var 0) hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper qone t' (var 1) hi)).eqTrans
      (qmul_one_right _ (delta_canonical _ _)))
  unfold gram weightedGram
  have hGram := right_map_cell (adjoint (idMat t') t' t') (idMat t') t' t' t' (var 1) (var 0) hi hj
  have hSum := idMat_gram_sum hi hj
  have hSel := (sum_delta_canonical (delta (var 1) (var 0) : PTm 2) t' (var 0) (var 1) hj
    (canonical_congr (deltaDF_at (var 0) (var 1)) (delta_canonical (var 1) (var 0)))).eqTrans
    (deltaDF_at (var 0) (var 1))
  exact value_equal_of_code (hId.eqTrans (hGram.eqTrans (hSum.eqTrans hSel)).eqSymm)

private def scaleMulRhsF : PTm 2 :=
  qmul (naturalPoint (sndT (var 1))) (delta (fstT (var 1)) (var 0))

private theorem scaleMulRhsF_at {t i j : PTm n} :
    Γ ⊢[PRAAx] inst2 scaleMulRhsF j (pairT i t) ≐ qmul (naturalPoint t) (delta i j) := by
  simp only [scaleMulRhsF, inst2, subst_qmul, subst_naturalPoint, subst_delta, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr
    (by ipra_congr (naturalPoint (var 0) : PTm 1) with [snd_pair i t] using [subst_naturalPoint])
    (by ipra_congr (delta (var 0) (var 1) : PTm 2) with [fst_pair i t, .eqRefl j] using [subst_delta])

private theorem scaleDiag_mul_id_sum {t i j : PTm n} (hi : Γ ⊢[PRAAx] lt i t)
    (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody t
        (scalarData (scaleDiag t) (idMat t) i j) ≐
      deltaSum scaleMulRhsF t j (pairT i t) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ t _ _ ?_
  ipra_enter [hk] with [hi, hj] using [scaleMulRhsF, subst_inst2, subst_pairT, subst_scalarData,
    subst_scaleDiag, subst_idMat, subst_delta]
  let t3 := Syn.shift t
  let i3 := Syn.shift i
  let j3 := Syn.shift j
  have hL := (diagonal_lookup (naturalPoint t3) t3 t3 i3 (var 0) hi hk).eqTrans
    (qmul_congr (.eqRefl _) (weight_upper (naturalPoint t3) t3 i3 hi))
  have hR := (diagonal_lookup qone t3 t3 (var 0) j3 hk hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper qone t3 (var 0) hk)).eqTrans
      (qmul_one_right _ (delta_canonical _ _)))
  have hTerm := (scalar_body_at (scaleDiag t3) (idMat t3) i3 j3 (var 0)).eqTrans
    ((qmul_congr hL hR).eqTrans ((qmul_commutative _ _).eqTrans
      ((qmul_congr (delta_symm_eq (var 0) j3) (.eqRefl _)).eqTrans
        (qmul_congr (.eqRefl _) (qmul_commutative (delta i3 (var 0)) (naturalPoint t3))))))
  exact hTerm.eqTrans ((qmul_congr (.eqRefl _) (scaleMulRhsF_at (t := t3) (i := i3) (j := var 0)).eqSymm).eqTrans
    (delta_body_at scaleMulRhsF j3 (var 0) (pairT i3 t3)).eqSymm)

theorem scaleDiag_mul_id (t : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (scaleDiag t) (idMat t) t) (diagonal (naturalPoint t) t t) t := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] using [subst_cell, subst_matrixProduct, subst_scaleDiag, subst_idMat,
    subst_diagonal, subst_naturalPoint]
  let t' := Syn.shift (Syn.shift t)
  have hProd := product_lookup (scaleDiag t') (idMat t') t' (var 1) (var 0) hi hj
  have hDiag := (diagonal_lookup (naturalPoint t') t' t' (var 1) (var 0) hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper (naturalPoint t') t' (var 1) hi)).eqTrans
      (qmul_commutative _ _))
  have hSum := scaleDiag_mul_id_sum hi hj
  have hSel := (sum_delta_canonical scaleMulRhsF t' (var 0) (pairT (var 1) t') hj
    (canonical_congr scaleMulRhsF_at (qmul_canonical _ _))).eqTrans scaleMulRhsF_at
  exact value_equal_of_code (hProd.eqTrans (hSum.eqTrans (hSel.eqTrans hDiag.eqSymm)))

private theorem neg_natural_succ (v : PTm n) :
    Γ ⊢[PRAAx] qadd (qnegative (naturalPoint v)) (qnegative qone) ≐
      qnegative (naturalPoint (succ v)) := by
  have hL := qnegative_congr (natural_signed (Γ := Γ) v)
  have hR := qnegative_congr (signed_one (Γ := Γ)).eqSymm
  refine (qadd_congr (hL.eqTrans (signed_neg _ _)) (hR.eqTrans (signed_neg _ _))).eqTrans ?_
  refine (signed_add zero v zero one).eqTrans ?_
  refine (signed_congr_parts (zero_add zero) (succ_eq_add_one v).eqSymm).eqTrans ?_
  exact (signed_neg (succ v) zero).eqSymm.eqTrans (qnegative_congr (natural_signed _).eqSymm)

theorem sum_const_neg_one (m x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (qnegative qone : PTm 2) m x ≐
      qnegative (naturalPoint m) := by
  ipra_binduct m using [GaussianRationalFiniteSum.subst_sum, subst_qnegative, subst_qone,
    subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      (signed_zero.eqSymm.eqTrans ((signed_neg zero zero).eqSymm.eqTrans
        ((qnegative_congr (signed_zero (Γ := Γ))).eqTrans
          (qnegative_congr natural_point_zero.eqSymm))))
  · ipra_step [ih] using [GaussianRationalFiniteSum.subst_sum, subst_qnegative, subst_qone,
      subst_naturalPoint]
    have hInst : inst2 (qnegative qone : PTm 2) (var 0) (Syn.shift x) = qnegative qone := by
      simp [inst2, subst_qnegative, subst_qone]
    have hStep := (GaussianRationalFiniteSum.sum_succ (qnegative qone : PTm 2) (var 0) (Syn.shift x)).eqTrans
      (qadd_congr ih (.eqRefl _))
    rw [hInst] at hStep
    exact hStep.eqTrans (neg_natural_succ (var 0))

/-! ## Section 2: Prime Block $A_p = p I_{p-1} - J_{p-1}$ and Inverse $B_p = I_{p-1} + J_{p-1}$ -/

def primeBlockBody : PTm 3 :=
  sel (eqb (var 0) (var 1)) (naturalPoint (pred (var 2))) (qnegative qone)

def primeBlock (p : PTm n) : PTm n := table primeBlockBody (pred p) (pred p) p

def primeInvBody : PTm 3 := qadd (delta (var 0) (var 1)) qone

def primeInv (p : PTm n) : PTm n := table primeInvBody (pred p) (pred p) zero

def primeInvFrameBody : PTm 3 := sel (eqb (var 0) (var 2)) qone (delta (var 0) (var 1))

def primeInvFrame (p : PTm n) : PTm n := table primeInvFrameBody p (pred p) (pred p)

ipra_subst primeBlock [subst_table, PTm.subst_pred]
ipra_subst primeInv [subst_table, PTm.subst_pred]
ipra_subst primeInvFrame [subst_table, PTm.subst_pred]

theorem primeBlock_at (p i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred p))
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] cell (primeBlock p) i j ≐
      sel (eqb i j) (naturalPoint (pred p)) (qnegative qone) := by
  refine (table_lookup primeBlockBody (pred p) (pred p) p i j hi hj).eqTrans ?_
  simp only [primeBlockBody, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_eqb, subst_naturalPoint,
    PTm.subst_pred, subst_qnegative, subst_qone, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

theorem primeInv_at (p i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred p))
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] cell (primeInv p) i j ≐ qadd (delta i j) qone := by
  refine (table_lookup primeInvBody (pred p) (pred p) zero i j hi hj).eqTrans ?_
  simp only [primeInvBody, subst_qadd, subst_delta, subst_qone, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem primeInvFrame_at (p r c : PTm n) (hr : Γ ⊢[PRAAx] lt r p)
    (hc : Γ ⊢[PRAAx] lt c (pred p)) :
    Γ ⊢[PRAAx] cell (primeInvFrame p) r c ≐ sel (eqb r (pred p)) qone (delta r c) := by
  refine (table_lookup primeInvFrameBody p (pred p) (pred p) r c hr hc).eqTrans ?_
  simp only [primeInvFrameBody, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_eqb, subst_qone, subst_delta,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

theorem integerCells_primeBlock (p : PTm n) :
    Γ ⊢[PRAAx] integerCells (primeBlock p) (pred p) := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] using [subst_isIntCell, subst_cell, subst_primeBlock, PTm.subst_pred]
  refine isIntCell_congr (primeBlock_at _ _ _ hi hj).eqSymm ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact isIntCell_congr (sel_one (eqb_of_eq Prf.hyp0)).eqSymm (isIntCell_natural _)
  · exact isIntCell_congr (sel_zero (eqb_of_ne Prf.hyp0)).eqSymm
      (isIntCell_qnegative isIntCell_qone)

theorem integerCells_primeInv (p : PTm n) :
    Γ ⊢[PRAAx] integerCells (primeInv p) (pred p) := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] using [subst_isIntCell, subst_cell, subst_primeInv, PTm.subst_pred]
  exact isIntCell_congr (primeInv_at _ _ _ hi hj).eqSymm
    (isIntCell_qadd (isIntCell_delta _ _) isIntCell_qone)

theorem primeBlock_canonical {p i j : PTm n} (hi : Γ ⊢[PRAAx] lt i (pred p))
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] canonical (cell (primeBlock p) i j) := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact canonical_congr ((primeBlock_at p i j hi.wk hj.wk).eqTrans (sel_one (eqb_of_eq Prf.hyp0)))
      (natural_point_canonical _)
  · exact canonical_congr ((primeBlock_at p i j hi.wk hj.wk).eqTrans (sel_zero (eqb_of_ne Prf.hyp0)))
      (qnegative_canonical qone)

private theorem natural_sub_one {p : PTm n} (hPos : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] qadd (naturalPoint p) (qnegative qone) ≐ naturalPoint (pred p) := by
  refine (qadd_congr (natural_signed p)
      ((qnegative_congr (signed_one (Γ := Γ)).eqSymm).eqTrans (signed_neg _ _))).eqTrans ?_
  refine (signed_add p zero zero one).eqTrans ?_
  have hBal : Γ ⊢[PRAAx] (p + zero) + zero ≐ pred p + (zero + one) :=
    (add_zero _).eqTrans ((add_zero p).eqTrans ((hPos.eqTrans (succ_eq_add_one (pred p))).eqTrans
      (congrAdd (.eqRefl _) (zero_add one).eqSymm)))
  exact (signed_congr hBal).eqTrans (natural_signed _).eqSymm

theorem primeBlock_cell_eq_sub {p i j : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] cell (primeBlock p) i j ≐ qadd (qmul (naturalPoint p) (delta i j)) (qnegative qone) := by
  have hPos := Common.pos_of_one_le (le_trans (le_succ_self one) hp)
  refine (primeBlock_at p i j hi hj).eqTrans ?_
  refine .orE (eq_or_ne i j) ?_ ?_
  · have hMul : (i ≐ j) :: Γ ⊢[PRAAx] qmul (naturalPoint p) (delta i j) ≐ naturalPoint p :=
      (qmul_congr (.eqRefl (naturalPoint p)) (delta_equal i j Prf.hyp0)).eqTrans
        (qmul_one_right _ (natural_point_canonical p))
    exact (sel_one (eqb_of_eq Prf.hyp0)).eqTrans
      ((natural_sub_one hPos.wk).eqSymm.eqTrans (qadd_congr hMul.eqSymm (.eqRefl _)))
  · have hMul : neg (i ≐ j) :: Γ ⊢[PRAAx] qmul (naturalPoint p) (delta i j) ≐ qzero :=
      (qmul_congr (.eqRefl (naturalPoint p)) (delta_unequal i j Prf.hyp0)).eqTrans
        (qmul_zero_right _)
    exact (sel_zero (eqb_of_ne Prf.hyp0)).eqTrans
      ((qzero_add (qnegative qone) (qnegative_canonical qone)).eqSymm.eqTrans
        (qadd_congr hMul.eqSymm (.eqRefl _)))

private theorem primeInvFrame_end {p c : PTm n} (hEndLt : Γ ⊢[PRAAx] lt (pred p) p)
    (hc : Γ ⊢[PRAAx] lt c (pred p)) :
    Γ ⊢[PRAAx] cell (primeInvFrame p) (pred p) c ≐ qone :=
  (primeInvFrame_at p (pred p) c hEndLt hc).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

private theorem primeInv_gram_pref {p i j : PTm n} (hPos : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody (pred p)
        (scalarData (adjoint (primeInvFrame p) p (pred p)) (primeInvFrame p) i j) ≐
      deltaSum (delta (var 1) (var 0) : PTm 2) (pred p) j i := by
  let dF : PTm 2 := delta (var 1) (var 0)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (pred p) _ _ ?_
  ipra_enter [hr] with [hi, hj, hPos]
    using [dF, subst_inst2, subst_pairT, subst_scalarData, subst_adjoint, subst_primeInvFrame,
      PTm.subst_pred, subst_delta]
  let p3 := Syn.shift p
  let i3 := Syn.shift i
  let j3 := Syn.shift j
  have hLePred := le_of_eq_add (d := one) (hPos.eqTrans (succ_eq_add_one (pred p3)))
  have hrFull := lt_of_lt_of_le hr hLePred
  have hNe := Common.ne_of_lt hr
  have hFrame1 := (primeInvFrame_at p3 (var 0) i3 hrFull hi).eqTrans (sel_zero (eqb_of_ne hNe))
  have hFrame2 := (primeInvFrame_at p3 (var 0) j3 hrFull hj).eqTrans (sel_zero (eqb_of_ne hNe))
  have hAdj := (adjoint_at (primeInvFrame p3) p3 (pred p3) (var 0) i3 hrFull hi).eqTrans
    ((point_congr hFrame1).eqTrans ((point_delta _ _).eqTrans (delta_symm_eq _ _)))
  have hTerm := (scalar_body_at (adjoint (primeInvFrame p3) p3 (pred p3)) (primeInvFrame p3)
      i3 j3 (var 0)).eqTrans
    ((qmul_congr hAdj hFrame2).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr (delta_symm_eq (var 0) j3) (.eqRefl _))))
  exact hTerm.eqTrans ((qmul_congr (.eqRefl _) (deltaDF_at (var 0) i3).eqSymm).eqTrans
    (delta_body_at dF j3 (var 0) i3).eqSymm)

theorem primeInv_gram {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarCellsEqual (primeInv p) (gram (primeInvFrame p) p (pred p)) (pred p) := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [hp] using [subst_cell, subst_primeInv, subst_gram,
    subst_primeInvFrame, PTm.subst_pred]
  let p' := Syn.shift (Syn.shift p)
  have hPos := Common.pos_of_one_le (le_trans (le_succ_self one) hp)
  have hInv := primeInv_at p' (var 1) (var 0) hi hj
  unfold gram weightedGram
  have hGram := right_map_cell (adjoint (primeInvFrame p') p' (pred p')) (primeInvFrame p')
    (pred p') p' (pred p') (var 1) (var 0) hi hj
  have hSplit := (GaussianRationalFiniteSum.sum_index_congr scalarBody hPos (.eqRefl _)).eqTrans
    (GaussianRationalFiniteSum.sum_succ scalarBody (pred p')
      (scalarData (adjoint (primeInvFrame p') p' (pred p')) (primeInvFrame p') (var 1) (var 0)))
  have hEndLt := le_congr (.eqRefl (succ (pred p'))) hPos.eqSymm (le_refl (succ (pred p')))
  have hAdj := (adjoint_at (primeInvFrame p') p' (pred p') (pred p') (var 1) hEndLt hi).eqTrans
    ((point_congr (primeInvFrame_end hEndLt hi)).eqTrans point_one)
  have hTailTerm := (scalar_body_at (adjoint (primeInvFrame p') p' (pred p')) (primeInvFrame p')
      (var 1) (var 0) (pred p')).eqTrans
    ((qmul_congr hAdj (primeInvFrame_end hEndLt hj)).eqTrans (qmul_one_right _ qone_canonical))
  have hPref := primeInv_gram_pref hPos hi hj
  have hSel := (sum_delta_canonical (delta (var 1) (var 0) : PTm 2) (pred p') (var 0) (var 1) hj
    (canonical_congr (deltaDF_at (var 0) (var 1)) (delta_canonical (var 1) (var 0)))).eqTrans
    (deltaDF_at (var 0) (var 1))
  exact value_equal_of_code
    (hInv.eqTrans ((qadd_congr (hPref.eqTrans hSel).eqSymm hTailTerm.eqSymm).eqTrans
      (hSplit.eqSymm.eqTrans hGram.eqSymm)))

private def mulInvT1 : PTm 2 :=
  qmul (delta (sndT (fstT (var 1))) (var 0))
    (cell (primeBlock (sndT (var 1))) (fstT (fstT (var 1))) (var 0))

private def mulInvT2 : PTm 2 :=
  qmul (delta (fstT (fstT (var 1))) (var 0)) (naturalPoint (sndT (var 1)))

private def mulInvT3 : PTm 2 := qnegative qone
private def mulInvT23 : PTm 2 := GaussianRationalFiniteSum.addBody mulInvT2 mulInvT3
private def mulInvT123 : PTm 2 := GaussianRationalFiniteSum.addBody mulInvT1 mulInvT23
private def mulInvF1 : PTm 2 := cell (primeBlock (sndT (var 1))) (fstT (var 1)) (var 0)
private def mulInvF2 : PTm 2 := naturalPoint (var 1)

private theorem mulInvT1_at (i j k p : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvT1 k (pairT (pairT i j) p) ≐
      qmul (delta j k) (cell (primeBlock p) i k) := by
  have hxI := (congrFst (fst_pair (Γ := Γ) (pairT i j) p)).eqTrans (fst_pair i j)
  have hxJ := (congrSnd (fst_pair (Γ := Γ) (pairT i j) p)).eqTrans (snd_pair i j)
  have hxP := snd_pair (Γ := Γ) (pairT i j) p
  simp only [mulInvT1, inst2, subst_qmul, subst_delta, subst_cell, subst_primeBlock, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr
    (by ipra_congr (delta (var 0) (var 1) : PTm 2) with [hxJ, .eqRefl k] using [subst_delta])
    (by ipra_congr (cell (primeBlock (var 0)) (var 1) (var 2) : PTm 3)
      with [hxP, hxI, .eqRefl k] using [subst_cell, subst_primeBlock, PTm.subst_pred])

private theorem mulInvT2_at (i j k p : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvT2 k (pairT (pairT i j) p) ≐
      qmul (delta i k) (naturalPoint p) := by
  have hxI := (congrFst (fst_pair (Γ := Γ) (pairT i j) p)).eqTrans (fst_pair i j)
  have hxP := snd_pair (Γ := Γ) (pairT i j) p
  simp only [mulInvT2, inst2, subst_qmul, subst_delta, subst_naturalPoint, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr
    (by ipra_congr (delta (var 0) (var 1) : PTm 2) with [hxI, .eqRefl k] using [subst_delta])
    (by ipra_congr (naturalPoint (var 0) : PTm 1) with [hxP] using [subst_naturalPoint])

private theorem mulInvT3_at (k x : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvT3 k x ≐ qnegative qone := by
  simp only [mulInvT3, inst2, subst_qnegative, subst_qone]
  exact .eqRefl _

private theorem mulInvT123_at (k x : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvT123 k x ≐
      qadd (inst2 mulInvT1 k x) (qadd (inst2 mulInvT2 k x) (inst2 mulInvT3 k x)) := by
  simp only [mulInvT123, mulInvT23, GaussianRationalFiniteSum.addBody, inst2, subst_qadd]
  exact .eqRefl _

private theorem mulInvF1_at (i k p : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvF1 k (pairT i p) ≐ cell (primeBlock p) i k := by
  simp only [mulInvF1, inst2, subst_cell, subst_primeBlock, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cell (primeBlock (var 0)) (var 1) (var 2) : PTm 3)
    with [snd_pair i p, fst_pair i p, .eqRefl k]
    using [subst_cell, subst_primeBlock, PTm.subst_pred]

private theorem mulInvF2_at (k p : PTm n) :
    Γ ⊢[PRAAx] inst2 mulInvF2 k p ≐ naturalPoint p := by
  simp only [mulInvF2, inst2, subst_naturalPoint]
  exact .eqRefl _

private theorem primeBlock_mul_inv_sum {p i j : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody (pred p)
        (scalarData (primeBlock p) (primeInv p) i j) ≐
      GaussianRationalFiniteSum.sum mulInvT123 (pred p) (pairT (pairT i j) p) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (pred p) _ _ ?_
  ipra_enter [hk] with [hi, hj, hp] using [subst_inst2, subst_pairT, subst_scalarData,
    subst_primeBlock, subst_primeInv, subst_delta, subst_qmul, subst_qadd, subst_qnegative,
    subst_qone, subst_naturalPoint, subst_fstT, subst_sndT, subst_cell, PTm.subst_pred]
  let p3 := Syn.shift p
  let i3 := Syn.shift i
  let j3 := Syn.shift j
  let x3 := pairT (pairT i3 j3) p3
  have hMul := (scalar_body_at (primeBlock p3) (primeInv p3) i3 j3 (var 0)).eqTrans
    (qmul_congr (.eqRefl _) (primeInv_at p3 (var 0) j3 hk hj))
  have hDist := hMul.eqTrans (qmul_add (cell (primeBlock p3) i3 (var 0)) (delta (var 0) j3) qone)
  refine hDist.eqTrans ((qadd_congr ?_ ?_).eqTrans (mulInvT123_at (var 0) x3).eqSymm)
  · exact ((qmul_commutative (cell (primeBlock p3) i3 (var 0)) (delta (var 0) j3)).eqTrans
      (qmul_congr (delta_symm_eq (var 0) j3) (.eqRefl _))).eqTrans
      (mulInvT1_at i3 j3 (var 0) p3).eqSymm
  · have hCan := primeBlock_canonical (p := p3) hi hk
    have hSub := (qmul_one_right _ hCan).eqTrans (primeBlock_cell_eq_sub hp hi hk)
    exact hSub.eqTrans (qadd_congr
      ((qmul_commutative (naturalPoint p3) (delta i3 (var 0))).eqTrans
        (mulInvT2_at i3 j3 (var 0) p3).eqSymm)
      (mulInvT3_at (var 0) x3).eqSymm)

private theorem primeBlock_mul_inv_s1 {p i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum mulInvT1 (pred p) (pairT (pairT i j) p) ≐
      cell (primeBlock p) i j := by
  have hS1Congr : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum mulInvT1 (pred p) (pairT (pairT i j) p) ≐
      deltaSum mulInvF1 (pred p) j (pairT i p) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (pred p) _ _ ?_
    ipra_enter [hk] with [hi, hj] using [mulInvT1, mulInvF1, subst_inst2, subst_pairT, subst_qmul,
      subst_delta, subst_cell, subst_primeBlock, subst_fstT, subst_sndT, PTm.subst_pred]
    let p3 := Syn.shift p
    let i3 := Syn.shift i
    let j3 := Syn.shift j
    exact (mulInvT1_at i3 j3 (var 0) p3).eqTrans
      ((qmul_congr (.eqRefl _) (mulInvF1_at i3 (var 0) p3).eqSymm).eqTrans
        (delta_body_at mulInvF1 j3 (var 0) (pairT i3 p3)).eqSymm)
  exact hS1Congr.eqTrans
    ((sum_delta_canonical mulInvF1 (pred p) j (pairT i p) hj
      (canonical_congr (mulInvF1_at i j p) (primeBlock_canonical hi hj))).eqTrans
      (mulInvF1_at i j p))

private theorem primeBlock_mul_inv_s2 {p i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (pred p)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum mulInvT2 (pred p) (pairT (pairT i j) p) ≐
      naturalPoint p := by
  have hS2Congr : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum mulInvT2 (pred p) (pairT (pairT i j) p) ≐
      deltaSum mulInvF2 (pred p) i p := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (pred p) _ _ ?_
    ipra_enter [hk] with [hi] using [mulInvT2, mulInvF2, subst_inst2, subst_pairT, subst_qmul,
      subst_delta, subst_naturalPoint, subst_fstT, subst_sndT]
    let p3 := Syn.shift p
    let i3 := Syn.shift i
    let j3 := Syn.shift j
    exact (mulInvT2_at i3 j3 (var 0) p3).eqTrans
      ((qmul_congr (.eqRefl _) (mulInvF2_at (var 0) p3).eqSymm).eqTrans
        (delta_body_at mulInvF2 i3 (var 0) p3).eqSymm)
  exact hS2Congr.eqTrans
    ((sum_delta_canonical mulInvF2 (pred p) i p hi
      (canonical_congr (mulInvF2_at i p) (natural_point_canonical p))).eqTrans (mulInvF2_at i p))

private theorem prime_sub_pred_one {p : PTm n} (hPos : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] qadd (naturalPoint p) (qnegative (naturalPoint (pred p))) ≐ qone := by
  refine (qadd_congr (natural_signed p)
    ((qnegative_congr (natural_signed (pred p))).eqTrans (signed_neg _ _))).eqTrans ?_
  refine (signed_add p zero zero (pred p)).eqTrans ?_
  have hBal : Γ ⊢[PRAAx] (p + zero) + zero ≐ one + (zero + pred p) :=
    (add_zero _).eqTrans ((add_zero p).eqTrans ((hPos.eqTrans (succ_eq_add_one (pred p))).eqTrans
      ((add_comm (pred p) one).eqTrans (congrAdd (.eqRefl one) (zero_add _).eqSymm))))
  exact (signed_congr hBal).eqTrans signed_one

private theorem qneg_one_add_one :
    Γ ⊢[PRAAx] qadd (qnegative qone) qone ≐ qzero :=
  (qadd_congr ((qnegative_congr signed_one.eqSymm).eqTrans (signed_neg one zero))
    signed_one.eqSymm).eqTrans ((signed_add zero one one zero).eqTrans
      ((signed_congr_parts (zero_add one) (add_zero one)).eqTrans
        ((signed_congr ((add_zero one).eqTrans (zero_add one).eqSymm)).eqTrans signed_zero)))

theorem primeBlock_mul_inv {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (primeBlock p) (primeInv p) (pred p))
      (diagonal (naturalPoint p) (pred p) (pred p)) (pred p) := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [hp] using [subst_cell, subst_matrixProduct, subst_primeBlock,
    subst_primeInv, subst_diagonal, subst_naturalPoint, PTm.subst_pred]
  let p' := Syn.shift (Syn.shift p)
  have hPos := Common.pos_of_one_le (le_trans (le_succ_self one) hp)
  have hProd := product_lookup (primeBlock p') (primeInv p') (pred p') (var 1) (var 0) hi hj
  have hDiag := (diagonal_lookup (naturalPoint p') (pred p') (pred p') (var 1) (var 0) hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper (naturalPoint p') (pred p') (var 1) hi)).eqTrans
      (qmul_commutative _ _))
  let x0 := pairT (pairT (var 1) (var 0)) p'
  have hSumEq := primeBlock_mul_inv_sum hp hi hj
  refine value_equal_of_code (hProd.eqTrans (hSumEq.eqTrans ?_))
  refine ((GaussianRationalFiniteSum.sum_add mulInvT1 mulInvT23 (pred p') x0).eqTrans
    (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_add mulInvT2 mulInvT3 (pred p') x0))).eqTrans ?_
  have hS1 := primeBlock_mul_inv_s1 hi hj
  have hS2 := primeBlock_mul_inv_s2 hi (j := var 0)
  have hDiffOne := prime_sub_pred_one hPos
  have hFinal := ((qadd_congr (primeBlock_cell_eq_sub hp hi hj) (.eqRefl qone)).eqTrans
    (qadd_associative (qmul (naturalPoint p') (delta (var 1) (var 0))) (qnegative qone) qone)).eqTrans
    ((qadd_congr (.eqRefl _) qneg_one_add_one).eqTrans
      (qadd_zero_right _ (qmul_canonical _ _)))
  exact (qadd_congr hS1 ((qadd_congr hS2 (sum_const_neg_one (pred p') x0)).eqTrans hDiffOne)).eqTrans
    (hFinal.eqTrans hDiag.eqSymm)

/-! ## Section 3: Prime-Power Factor $C_{p,e}$ and Partner $G_{p,e}$ -/

def ppForm (p e : PTm n) : PTm n :=
  kron (scaleDiag (pw p e)) (primeBlock p) (pw p e) (pw p e) (pred p) (pred p)

def ppInv (p e : PTm n) : PTm n :=
  kron (idMat (pw p e)) (primeInv p) (pw p e) (pw p e) (pred p) (pred p)

def ppInvFrame (p e : PTm n) : PTm n :=
  kron (idMat (pw p e)) (primeInvFrame p) (pw p e) (pw p e) p (pred p)

ipra_subst ppForm [subst_kron, subst_scaleDiag, subst_primeBlock, pw, subst_ap2, PTm.subst_pred]
ipra_subst ppInv [subst_kron, subst_idMat, subst_primeInv, pw, subst_ap2, PTm.subst_pred]
ipra_subst ppInvFrame [subst_kron, subst_idMat, subst_primeInvFrame, pw, subst_ap2, PTm.subst_pred]

theorem integerCells_ppForm (p e : PTm n) :
    Γ ⊢[PRAAx] integerCells (ppForm p e) (pw p e * pred p) :=
  integerCells_of_isKron (kron_isKron _ _ _ _ _ _) (integerCells_scaleDiag _)
    (integerCells_primeBlock p)

theorem integerCells_ppInv (p e : PTm n) :
    Γ ⊢[PRAAx] integerCells (ppInv p e) (pw p e * pred p) :=
  integerCells_of_isKron (kron_isKron _ _ _ _ _ _) (integerCells_idMat _)
    (integerCells_primeInv p)

theorem ppInv_gram {p e : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarCellsEqual (ppInv p e)
      (gram (ppInvFrame p e) (pw p (succ e)) (pw p e * pred p)) (pw p e * pred p) := by
  have hGramKron := gram_kron (kron_isKron (Γ := Γ) (idMat (pw p e)) (primeInvFrame p)
    (pw p e) (pw p e) p (pred p))
  have hEqRaw : Γ ⊢[PRAAx] scalarCellsEqual (ppInv p e)
      (gram (ppInvFrame p e) (pw p e * p) (pw p e * pred p)) (pw p e * pred p) :=
    scalarCellsEqual_of_isKron (kron_isKron _ _ _ _ _ _) hGramKron (idMat_gram _) (primeInv_gram hp)
  have hGramHeight : Γ ⊢[PRAAx] gram (ppInvFrame p e) (pw p e * p) (pw p e * pred p) ≐
      gram (ppInvFrame p e) (pw p (succ e)) (pw p e * pred p) := by
    ipra_congr (gram (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, (pw_succ p e).eqSymm, .eqRefl _] using [subst_gram]
  exact scalarCellsEqual_congr_right hGramHeight hEqRaw

theorem ppForm_mul_ppInv {p e : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (ppForm p e) (ppInv p e) (pw p e * pred p))
      (diagonal (naturalPoint (pw p (succ e))) (pw p e * pred p) (pw p e * pred p))
      (pw p e * pred p) := by
  have hProd := matrixProduct_kron_diagonal
    (kron_isKron (Γ := Γ) (scaleDiag (pw p e)) (primeBlock p) (pw p e) (pw p e) (pred p) (pred p))
    (kron_isKron (Γ := Γ) (idMat (pw p e)) (primeInv p) (pw p e) (pw p e) (pred p) (pred p))
    (scaleDiag_mul_id (pw p e)) (primeBlock_mul_inv hp)
  have hDiag : Γ ⊢[PRAAx] diagonal (naturalPoint (pw p e * p)) (pw p e * pred p) (pw p e * pred p) ≐
      diagonal (naturalPoint (pw p (succ e))) (pw p e * pred p) (pw p e * pred p) :=
    diagonal_congr_scalar (by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [(pw_succ p e).eqSymm] using [subst_naturalPoint])
  exact scalarCellsEqual_congr_right hDiag hProd

/-! ## Section 4: Iterated Kronecker Product Over Arbitrary Prime-Power Lists -/

def iterWidth (P E : PTm 2) (k x : PTm n) : PTm n :=
  ap2 (prodF (pw P E * pred P)) k x

def iterModulus (P E : PTm 2) (k x : PTm n) : PTm n :=
  ap2 (prodF (pw P (succ E))) k x

def iterStateBase : PTm 1 := pairT (idMat one) (pairT (idMat one) (idMat one))

def iterStateStep (P E : PTm 2) : PTm 3 :=
  let p := inst2 P (var 0) (var 2)
  let e := inst2 E (var 0) (var 2)
  let w := iterWidth P E (var 0) (var 2)
  let q := iterModulus P E (var 0) (var 2)
  let w' := pw p e * pred p
  let q' := pw p (succ e)
  pairT (kron (fstT (var 1)) (ppForm p e) w w w' w')
    (pairT (kron (fstT (sndT (var 1))) (ppInv p e) w w w' w')
           (kron (sndT (sndT (var 1))) (ppInvFrame p e) q w q' w'))

def iterState (P E : PTm 2) (k x : PTm n) : PTm n :=
  ap2 (rec2 iterStateBase (iterStateStep P E)) k x

def iterForm (P E : PTm 2) (k x : PTm n) : PTm n := fstT (iterState P E k x)
def iterInv (P E : PTm 2) (k x : PTm n) : PTm n := fstT (sndT (iterState P E k x))
def iterInvFrame (P E : PTm 2) (k x : PTm n) : PTm n := sndT (sndT (iterState P E k x))

ipra_subst iterWidth [subst_ap2]
ipra_subst iterModulus [subst_ap2]
ipra_subst iterState [subst_ap2]
ipra_subst iterForm [subst_fstT, subst_iterState]
ipra_subst iterInv [subst_fstT, subst_sndT, subst_iterState]
ipra_subst iterInvFrame [subst_sndT, subst_iterState]

theorem iterWidth_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterWidth P E zero x ≐ one := prod_zero _ _

theorem iterModulus_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterModulus P E zero x ≐ one := prod_zero _ _

theorem iterWidth_succ (P E : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] iterWidth P E (succ k) x ≐
      iterWidth P E k x * (pw (inst2 P k x) (inst2 E k x) * pred (inst2 P k x)) := by
  refine (prod_succ _ k x).eqTrans ?_
  simp only [pw, subst_ap2, PTm.subst_mul, PTm.subst_pred, inst2]
  exact .eqRefl _

theorem iterModulus_succ (P E : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] iterModulus P E (succ k) x ≐
      iterModulus P E k x * pw (inst2 P k x) (succ (inst2 E k x)) := by
  refine (prod_succ _ k x).eqTrans ?_
  simp only [pw, subst_ap2, PTm.subst_succ, inst2]
  exact .eqRefl _

theorem iterState_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterState P E zero x ≐ pairT (idMat one) (pairT (idMat one) (idMat one)) := by
  refine (rec2_zero iterStateBase (iterStateStep P E) x).eqTrans ?_
  simp only [iterStateBase, subst_pairT, subst_idMat, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

theorem iterForm_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterForm P E zero x ≐ idMat one :=
  (congrFst (iterState_zero P E x)).eqTrans (fst_pair _ _)

theorem iterInv_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterInv P E zero x ≐ idMat one :=
  (congrFst ((congrSnd (iterState_zero P E x)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem iterInvFrame_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterInvFrame P E zero x ≐ idMat one :=
  (congrSnd ((congrSnd (iterState_zero P E x)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

private theorem subst_inst2_step {k s x : PTm n} (t : PTm 2) :
    Syn.subst ![k, s, x] (inst2 t (var 0) (var 2)) = inst2 t k x := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext i; fin_cases i <;> simp

theorem iterState_succ (P E : PTm 2) (k x : PTm n) :
    let p := inst2 P k x
    let e := inst2 E k x
    let w := iterWidth P E k x
    let q := iterModulus P E k x
    let w' := pw p e * pred p
    let q' := pw p (succ e)
    Γ ⊢[PRAAx] iterState P E (succ k) x ≐
      pairT (kron (iterForm P E k x) (ppForm p e) w w w' w')
        (pairT (kron (iterInv P E k x) (ppInv p e) w w w' w')
               (kron (iterInvFrame P E k x) (ppInvFrame p e) q w q' w')) := by
  refine (rec2_succ iterStateBase (iterStateStep P E) k x).eqTrans ?_
  simp only [iterStateStep, subst_pairT, subst_kron, subst_ppForm, subst_ppInv, subst_ppInvFrame,
    subst_iterWidth, subst_iterModulus, subst_fstT, subst_sndT, subst_inst2_step,
    pw, subst_ap2, PTm.subst_mul, PTm.subst_pred, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

theorem iterForm_succ (P E : PTm 2) (k x : PTm n) :
    let p := inst2 P k x; let e := inst2 E k x
    let w := iterWidth P E k x; let w' := pw p e * pred p
    Γ ⊢[PRAAx] iterForm P E (succ k) x ≐ kron (iterForm P E k x) (ppForm p e) w w w' w' :=
  (congrFst (iterState_succ P E k x)).eqTrans (fst_pair _ _)

theorem iterInv_succ (P E : PTm 2) (k x : PTm n) :
    let p := inst2 P k x; let e := inst2 E k x
    let w := iterWidth P E k x; let w' := pw p e * pred p
    Γ ⊢[PRAAx] iterInv P E (succ k) x ≐ kron (iterInv P E k x) (ppInv p e) w w w' w' :=
  (congrFst ((congrSnd (iterState_succ P E k x)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem iterInvFrame_succ (P E : PTm 2) (k x : PTm n) :
    let p := inst2 P k x; let e := inst2 E k x
    let w := iterWidth P E k x; let q := iterModulus P E k x
    let w' := pw p e * pred p; let q' := pw p (succ e)
    Γ ⊢[PRAAx] iterInvFrame P E (succ k) x ≐ kron (iterInvFrame P E k x) (ppInvFrame p e) q w q' w' :=
  (congrSnd ((congrSnd (iterState_succ P E k x)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

def iterInvSpec (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  le one (iterWidth P E k x) ⋏
  le one (iterModulus P E k x) ⋏
  integerCells (iterForm P E k x) (iterWidth P E k x) ⋏
  integerCells (iterInv P E k x) (iterWidth P E k x) ⋏
  scalarCellsEqual (iterInv P E k x)
    (gram (iterInvFrame P E k x) (iterModulus P E k x) (iterWidth P E k x)) (iterWidth P E k x) ⋏
  scalarCellsEqual (matrixProduct (iterForm P E k x) (iterInv P E k x) (iterWidth P E k x))
    (diagonal (naturalPoint (iterModulus P E k x)) (iterWidth P E k x) (iterWidth P E k x))
    (iterWidth P E k x)

ipra_subst iterInvSpec [subst_iterWidth, subst_iterModulus, subst_iterForm, subst_iterInv,
  subst_iterInvFrame, subst_integerCells, subst_scalarCellsEqual, subst_matrixProduct,
  subst_gram, subst_diagonal, subst_naturalPoint, one]

private theorem one_le_pw {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) (e : PTm n) :
    Γ ⊢[PRAAx] le one (pw a e) := by
  ipra_induct e using [pw, subst_ap2]
  · exact le_congr (.eqRefl one) (pw_zero a).eqSymm (le_refl one)
  · ipra_step [ih] with [ha] using [pw, subst_ap2]
    exact le_congr (.eqRefl one) (pw_succ (Syn.shift a) (var 0)).eqSymm (Common.one_le_mul _ _ ih ha)

private theorem gram_congr_args {M1 M2 q1 q2 w1 w2 : PTm n} (hM : Γ ⊢[PRAAx] M1 ≐ M2)
    (hq : Γ ⊢[PRAAx] q1 ≐ q2) (hw : Γ ⊢[PRAAx] w1 ≐ w2) :
    Γ ⊢[PRAAx] gram M1 q1 w1 ≐ gram M2 q2 w2 := by
  ipra_congr (gram (var 0) (var 1) (var 2) : PTm 3) with [hM, hq, hw] using [subst_gram]

private theorem matrixProduct_congr_args {A1 A2 B1 B2 w1 w2 : PTm n} (hA : Γ ⊢[PRAAx] A1 ≐ A2)
    (hB : Γ ⊢[PRAAx] B1 ≐ B2) (hw : Γ ⊢[PRAAx] w1 ≐ w2) :
    Γ ⊢[PRAAx] matrixProduct A1 B1 w1 ≐ matrixProduct A2 B2 w2 := by
  ipra_congr (matrixProduct (var 0) (var 1) (var 2) : PTm 3) with [hA, hB, hw]
    using [subst_matrixProduct]

private theorem diagonal_nat_congr {q1 q2 w1 w2 : PTm n} (hq : Γ ⊢[PRAAx] q1 ≐ q2)
    (hw : Γ ⊢[PRAAx] w1 ≐ w2) :
    Γ ⊢[PRAAx] diagonal (naturalPoint q1) w1 w1 ≐ diagonal (naturalPoint q2) w2 w2 := by
  ipra_congr (diagonal (naturalPoint (var 0)) (var 1) (var 1) : PTm 2) with [hq, hw]
    using [subst_diagonal, subst_naturalPoint]

theorem iter_spec (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] iterInvSpec P E L x := by
  ipra_binduct_upto L using [subst_iterInvSpec]
  · have hw0 := iterWidth_zero (Γ := Γ) P E x
    have hq0 := iterModulus_zero (Γ := Γ) P E x
    have hc0 := iterForm_zero (Γ := Γ) P E x
    have hg0 := iterInv_zero (Γ := Γ) P E x
    have hm0 := iterInvFrame_zero (Γ := Γ) P E x
    have hPosW0 : Γ ⊢[PRAAx] le one (iterWidth P E zero x) := le_congr (.eqRefl one) hw0.eqSymm (le_refl one)
    have hPosQ0 : Γ ⊢[PRAAx] le one (iterModulus P E zero x) := le_congr (.eqRefl one) hq0.eqSymm (le_refl one)
    have hIntC0 : Γ ⊢[PRAAx] integerCells (iterForm P E zero x) (iterWidth P E zero x) :=
      integerCells_congr hc0.eqSymm hw0.eqSymm (integerCells_idMat one)
    have hIntG0 : Γ ⊢[PRAAx] integerCells (iterInv P E zero x) (iterWidth P E zero x) :=
      integerCells_congr hg0.eqSymm hw0.eqSymm (integerCells_idMat one)
    have hGramEq : Γ ⊢[PRAAx] gram (idMat one) one one ≐
        gram (iterInvFrame P E zero x) (iterModulus P E zero x) (iterWidth P E zero x) := by
      ipra_congr (gram (var 0) (var 1) (var 2) : PTm 3) with [hm0.eqSymm, hq0.eqSymm, hw0.eqSymm]
        using [subst_gram]
    have hGram0 := scalarCellsEqual_congr hg0.eqSymm hGramEq hw0.eqSymm (idMat_gram one)
    have hProdEq : Γ ⊢[PRAAx] matrixProduct (idMat one) (idMat one) one ≐
        matrixProduct (iterForm P E zero x) (iterInv P E zero x) (iterWidth P E zero x) := by
      ipra_congr (matrixProduct (var 0) (var 1) (var 2) : PTm 3) with [hc0.eqSymm, hg0.eqSymm, hw0.eqSymm]
        using [subst_matrixProduct]
    have hDiagEq : Γ ⊢[PRAAx] diagonal (naturalPoint one) one one ≐
        diagonal (naturalPoint (iterModulus P E zero x)) (iterWidth P E zero x) (iterWidth P E zero x) := by
      ipra_congr (diagonal (naturalPoint (var 0)) (var 1) (var 1) : PTm 2) with [hq0.eqSymm, hw0.eqSymm]
        using [subst_diagonal, subst_naturalPoint]
    have hIdProd : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (idMat one) (idMat one) one)
        (diagonal (naturalPoint one) one one) one := by
      have hScaleEq : Γ ⊢[PRAAx] scaleDiag one ≐ idMat one :=
        diagonal_congr_scalar natural_point_one
      have hLeft : Γ ⊢[PRAAx] matrixProduct (scaleDiag one) (idMat one) one ≐
          matrixProduct (idMat one) (idMat one) one := by
        ipra_congr (matrixProduct (var 0) (idMat one) one : PTm 1) with [hScaleEq]
          using [subst_matrixProduct]
      exact scalarCellsEqual_congr hLeft (.eqRefl _) (.eqRefl _) (scaleDiag_mul_id one)
    have hProd0 := scalarCellsEqual_congr hProdEq hDiagEq hw0.eqSymm hIdProd
    exact .andI hPosW0 (.andI hPosQ0 (.andI hIntC0 (.andI hIntG0 (.andI hGram0 hProd0))))
  · ipra_step [ih, hlt] using [subst_iterInvSpec]
    let x1 := Syn.shift x
    let p := inst2 P (var 0) x1
    let e := inst2 E (var 0) x1
    let w := iterWidth P E (var 0) x1
    let q := iterModulus P E (var 0) x1
    let C := iterForm P E (var 0) x1
    let G := iterInv P E (var 0) x1
    let M := iterInvFrame P E (var 0) x1
    let w' := pw p e * pred p
    let q' := pw p (succ e)
    let wNext := iterWidth P E (succ (var 0)) x1
    let qNext := iterModulus P E (succ (var 0)) x1
    let CNext := iterForm P E (succ (var 0)) x1
    let GNext := iterInv P E (succ (var 0)) x1
    let MNext := iterInvFrame P E (succ (var 0)) x1
    have hp : _ ⊢[PRAAx] le two p := hBases.allOpen.wk2.impE hlt
    have hp1 : _ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp
    have hPosPred := Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp)
    have hw'Pos : _ ⊢[PRAAx] le one w' := Common.one_le_mul _ _ (one_le_pw hp1 e) hPosPred
    have hq'Pos : _ ⊢[PRAAx] le one q' := one_le_pw hp1 (succ e)
    have hPosW : _ ⊢[PRAAx] le one w := ih.andE₁
    have hPosQ : _ ⊢[PRAAx] le one q := ih.andE₂.andE₁
    have hIntC : _ ⊢[PRAAx] integerCells C w := ih.andE₂.andE₂.andE₁
    have hIntG : _ ⊢[PRAAx] integerCells G w := ih.andE₂.andE₂.andE₂.andE₁
    have hGramG : _ ⊢[PRAAx] scalarCellsEqual G (gram M q w) w := ih.andE₂.andE₂.andE₂.andE₂.andE₁
    have hProdCG : _ ⊢[PRAAx] scalarCellsEqual (matrixProduct C G w) (diagonal (naturalPoint q) w w) w :=
      ih.andE₂.andE₂.andE₂.andE₂.andE₂
    let Δ := lt (var 0) (Syn.shift L) :: iterInvSpec P E (var 0) x1 :: List.map Fm.shift Γ
    have hwStep := iterWidth_succ (Γ := Δ) P E (var 0) x1
    have hqStep := iterModulus_succ (Γ := Δ) P E (var 0) x1
    have hCStep := iterForm_succ (Γ := Δ) P E (var 0) x1
    have hGStep := iterInv_succ (Γ := Δ) P E (var 0) x1
    have hMStep := iterInvFrame_succ (Γ := Δ) P E (var 0) x1
    have hPosWNext : Δ ⊢[PRAAx] le one wNext :=
      le_congr (.eqRefl one) hwStep.eqSymm (Common.one_le_mul _ _ hPosW hw'Pos)
    have hPosQNext : Δ ⊢[PRAAx] le one qNext :=
      le_congr (.eqRefl one) hqStep.eqSymm (Common.one_le_mul _ _ hPosQ hq'Pos)
    have hKronC := kron_isKron (Γ := Δ) C (ppForm p e) w w w' w'
    have hKronG := kron_isKron (Γ := Δ) G (ppInv p e) w w w' w'
    have hKronM := kron_isKron (Γ := Δ) M (ppInvFrame p e) q w q' w'
    have hIntCNext := integerCells_congr hCStep.eqSymm hwStep.eqSymm
      (integerCells_of_isKron hKronC hIntC (integerCells_ppForm p e))
    have hIntGNext := integerCells_congr hGStep.eqSymm hwStep.eqSymm
      (integerCells_of_isKron hKronG hIntG (integerCells_ppInv p e))
    have hGramKron := scalarCellsEqual_of_isKron hKronG (gram_kron hKronM) hGramG (ppInv_gram hp)
    have hGramNextEq := gram_congr_args hMStep.eqSymm hqStep.eqSymm hwStep.eqSymm
    have hGramNext := scalarCellsEqual_congr hGStep.eqSymm hGramNextEq hwStep.eqSymm hGramKron
    have hProdKron := matrixProduct_kron_diagonal hKronC hKronG hProdCG (ppForm_mul_ppInv hp)
    have hProdNextEq := matrixProduct_congr_args hCStep.eqSymm hGStep.eqSymm hwStep.eqSymm
    have hDiagNextEq := diagonal_nat_congr hqStep.eqSymm hwStep.eqSymm
    have hProdNext := scalarCellsEqual_congr hProdNextEq hDiagNextEq hwStep.eqSymm hProdKron
    exact .andI hPosWNext (.andI hPosQNext (.andI hIntCNext (.andI hIntGNext (.andI hGramNext hProdNext))))

theorem general_conductor_discriminant_coprime (P E : PTm 2) (L x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hCop : Γ ⊢[PRAAx] neg (rem (num 9239 * iterModulus P E L x) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc
      (kron block (iterForm P E L x) two two (iterWidth P E L x) (iterWidth P E L x))
      (two * iterWidth P E L x)) p ≐ zero) := by
  have hSpec := iter_spec P E L x hBases
  have hPosQ : Γ ⊢[PRAAx] le one (iterModulus P E L x) := hSpec.andE₂.andE₁
  have hIntC : Γ ⊢[PRAAx] integerCells (iterForm P E L x) (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₁
  have hIntG : Γ ⊢[PRAAx] integerCells (iterInv P E L x) (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₁
  have hGramG : Γ ⊢[PRAAx] scalarCellsEqual (iterInv P E L x)
      (gram (iterInvFrame P E L x) (iterModulus P E L x) (iterWidth P E L x))
      (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₂.andE₁
  have hProdCG : Γ ⊢[PRAAx] scalarCellsEqual
      (matrixProduct (iterForm P E L x) (iterInv P E L x) (iterWidth P E L x))
      (diagonal (naturalPoint (iterModulus P E L x)) (iterWidth P E L x) (iterWidth P E L x))
      (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₂.andE₂
  exact block_kron_discriminant_coprime hp hPosQ
    (kron_isKron block (iterForm P E L x) two two (iterWidth P E L x) (iterWidth P E L x))
    hIntC hIntG hGramG hProdCG hCop

/-! ## Section 5: Ordinary Conductor & Tower Conductor Discriminant Coprimality -/

def ordinaryCycForm (α β : PTm 1) (x : PTm n) : PTm n :=
  iterForm bases (exponents α β) (num 5) x

def ordinaryLattice (α β : PTm 1) (x : PTm n) : PTm n :=
  kron block (ordinaryCycForm α β x) two two
    (iterWidth bases (exponents α β) (num 5) x) (iterWidth bases (exponents α β) (num 5) x)

def towerAlpha : PTm 1 := succ (succ (succ (fstT (var 0))))
def towerBeta : PTm 1 := succ (sndT (var 0))

def towerLattice (s e : PTm n) : PTm n :=
  ordinaryLattice towerAlpha towerBeta (pairT s e)

private theorem detDisc_congr {K m1 m2 : PTm n} (h : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] detDisc K m1 ≐ detDisc K m2 := by
  ipra_congr (detDisc (var 0) (var 1) : PTm 2) with [.eqRefl K, h]
    using [detDisc, subst_detPos, subst_detNeg, PTm.subst_monus]

private theorem rem_congr_left {a1 a2 p : PTm n} (h : Γ ⊢[PRAAx] a1 ≐ a2) :
    Γ ⊢[PRAAx] rem a1 p ≐ rem a2 p :=
  congrAp2 remF h (.eqRefl p)

private theorem prime_not_dvd_mul {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] neg (rem a p ≐ zero)) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (a * b) p ≐ zero) := by
  have h2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hq := prime_eq_succ_pred hp
  refine .impI ?_
  have hc := DiophantineNumberTheory.Coprime.coprime_mul hq (gcd_prime hp ha) (gcd_prime hp hb)
  have pe : (rem (a * b) p ≐ zero) :: Γ ⊢[PRAAx] p ≐ one :=
    DiophantineNumberTheory.Coprime.eq_one_of_coprime_dvd hq.wk hc.wk Prf.hyp0
  exact lt_irrefl one _ (le_congr (.eqRefl two) pe h2.wk)

private theorem not_dvd_of_lt {c p : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hlt : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] neg (rem c p ≐ zero) := by
  refine .impI ?_
  have hpPos := Common.pos_of_one_le (le_trans hc (le_of_lt hlt))
  have hRem := (Division.div_mod_of_lt hpPos hlt).andE₂
  have hc0 : (rem c p ≐ zero) :: Γ ⊢[PRAAx] c ≐ zero := hRem.wk.eqSymm.eqTrans Prf.hyp0
  exact lt_irrefl zero _ (le_congr (.eqRefl (succ zero)) hc0 hc.wk)

theorem ordinary_conductor_discriminant_coprime (α β : PTm 1) (x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h9239 : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero))
    (hq : Γ ⊢[PRAAx] neg (rem (conductor (inst1 α x) (inst1 β x)) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc (ordinaryLattice α β x)
      (two * phi (conductor (inst1 α x) (inst1 β x)))) p ≐ zero) := by
  have hWidth : Γ ⊢[PRAAx] iterWidth bases (exponents α β) (num 5) x ≐
      phi (conductor (inst1 α x) (inst1 β x)) := degree_totient α β x
  have hMod : Γ ⊢[PRAAx] iterModulus bases (exponents α β) (num 5) x ≐
      conductor (inst1 α x) (inst1 β x) := power_product α β x
  have hModNz : Γ ⊢[PRAAx] neg (rem (iterModulus bases (exponents α β) (num 5) x) p ≐ zero) := by
    refine .impI (.impE hq.wk ?_)
    exact (rem_congr_left hMod.wk.eqSymm).eqTrans Prf.hyp0
  have hProdNz := prime_not_dvd_mul hp h9239 hModNz
  have hRaw := general_conductor_discriminant_coprime bases (exponents α β) (num 5) x p hp
    (bases_guard (num 5) x) hProdNz
  have hDetEq : Γ ⊢[PRAAx] detDisc (ordinaryLattice α β x)
        (two * iterWidth bases (exponents α β) (num 5) x) ≐
      detDisc (ordinaryLattice α β x) (two * phi (conductor (inst1 α x) (inst1 β x))) :=
    detDisc_congr (congrMul (.eqRefl two) hWidth)
  refine .impI (.impE hRaw.wk ?_)
  exact (rem_congr_left hDetEq.wk).eqTrans Prf.hyp0

theorem ordinary_tower_discriminant_coprime_of_room (s e p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p) :
    Γ ⊢[PRAAx] neg (rem (detDisc (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p ≐ zero) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let x0 := pairT s e
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha x0 ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta x0 ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta]
      using [SpreadNeighborOrdinaryConductor.subst_conductor]
  have hPhi : Γ ⊢[PRAAx] phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐ phi q := by
    ipra_congr (phi (var 0) : PTm 1) with [hCond] using [phi]
  have he1 : Γ ⊢[PRAAx] le one (pw (num 3) e) := one_le_pw (by ipra_le!) e
  have hs1 : Γ ⊢[PRAAx] le one (pw two s) := one_le_pw (by ipra_le!) s
  have hProdPos : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e * pw two s) := by
    have ha : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e) :=
      le_congr (Common.mul_one_right (num 3)) (.eqRefl _) (mul_le_mul_left (num 3) he1)
    have hb : Γ ⊢[PRAAx] le (num 3 * pw (num 3) e) (num 3 * pw (num 3) e * pw two s) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hs1)
    exact le_trans ha hb
  have hPhiLow : Γ ⊢[PRAAx] le (num 11520) (phi q) := by
    have hMul : Γ ⊢[PRAAx] le (num 3840 * num 3) (num 3840 * (num 3 * pw (num 3) e * pw two s)) :=
      mul_le_mul_left (num 3840) hProdPos
    refine le_congr (by ipra_ring : Γ ⊢[PRAAx] num 11520 ≐ num 3840 * num 3).eqSymm
      (tower_totient s e).eqSymm hMul
  have hPFloor : Γ ⊢[PRAAx] le (num 46081) p := by
    have hStep1 : Γ ⊢[PRAAx] le (succ (num 4 * num 11520)) (succ (num 4 * phi q)) :=
      Order.succ_le_succ (mul_le_mul_left (num 4) hPhiLow)
    exact le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 46081 ≐ succ (num 4 * num 11520)).eqSymm
      (.eqRefl _) hStep1) hRoom
  have h9239 : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h18480 : Γ ⊢[PRAAx] neg (rem (num 18480) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h3 : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (by ipra_le! : Γ ⊢[PRAAx] lt two (num 46081)) hPFloor)
  have hPow3 := SpreadNeighborDeterminantDivisor.prime_to_power hp h3 e
  have hPow2 := SpreadNeighborDeterminantDivisor.prime_to_power hp h2 s
  have hQNz : Γ ⊢[PRAAx] neg (rem q p ≐ zero) :=
    prime_not_dvd_mul hp h18480 (prime_not_dvd_mul hp (prime_not_dvd_mul hp h3 hPow3) hPow2)
  have hCondNz : Γ ⊢[PRAAx] neg (rem (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) p ≐ zero) := by
    refine .impI (.impE hQNz.wk ?_)
    exact (rem_congr_left hCond.wk.eqSymm).eqTrans Prf.hyp0
  have hCop := ordinary_conductor_discriminant_coprime towerAlpha towerBeta x0 p hp h9239 hCondNz
  have hDetEq : Γ ⊢[PRAAx] detDisc (towerLattice s e)
        (two * phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0))) ≐
      detDisc (towerLattice s e) (two * phi q) :=
    detDisc_congr (congrMul (.eqRefl two) hPhi)
  refine .impI (.impE hCop.wk ?_)
  exact (rem_congr_left hDetEq.wk).eqTrans Prf.hyp0

#print axioms primeInv_gram
#print axioms primeBlock_mul_inv
#print axioms ppForm_mul_ppInv
#print axioms iter_spec
#print axioms general_conductor_discriminant_coprime
#print axioms ordinary_conductor_discriminant_coprime
#print axioms ordinary_tower_discriminant_coprime_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse
