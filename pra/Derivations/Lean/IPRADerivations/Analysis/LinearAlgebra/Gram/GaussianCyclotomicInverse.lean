import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerOperations
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Inverse matrices for cyclotomic Gram forms

Build the prime blocks, their Gram partners and the iterated
Kronecker formulas over lists of arbitrary prime powers. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalMultiples (signed_natural)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr subst_qzero subst_qadd subst_qmul qmul_canonical)
open GaussianRationalSyntheticDivision
  (qone qzero_canonical qone_canonical qadd_congr qmul_congr qmul_zero_right qzero_add subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical subst_qnegative)
open GaussianRationalConjugation (point_congr point_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right qadd_zero_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_one subst_naturalPoint)
open SourceCoefficientReductionSignedScalar
  (signed_congr signed_congr_parts signed_zero signed_one signed_add signed_neg signed_canonical)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta
  delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums
  (scalarData scalarBody scalar_body_at deltaSum delta_body_at sum_delta_canonical matrixProduct
   product_lookup subst_scalarData subst_matrixProduct)
open GaussianScalarDeterminant
  (scalarCellsEqual scalarRowEqual subst_scalarCellsEqual)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup subst_diagonal weight_upper)
open GaussianRationalValueEquality (value_equal_of_code)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint subst_gram)
open TerminalRowWeightedGram (weightedGram)
open SpreadCodedKroneckerDeterminant
  (integerRow integerCells isIntCell_congr isIntCell_qone isIntCell_qnegative isIntCell_qadd
   isIntCell_natural kron kron_isKron integerCells_of_isKron scalarCellsEqual_of_isKron gram_kron
   matrixProduct_kron_diagonal subst_isIntCell subst_integerRow subst_kron)

open GaussianIntegerCells (rightMap_same_matrixProduct adjoint_at_integerRect)
open GaussianKroneckerOperations (inverseBlock subst_inverseBlock inverseBlock_kron
  scalarCellsEqual_of_same diagonal_same_matScale_id diagonal_canonical
  self_adjoint_diagonal self_adjoint_kron)
open GaussianPrimeScaling (point_naturalPoint)
open SpreadCodedMatrixAlgebra (matId matScale_one matId_canonical rightMap_id_right
  sameBit sameBit_of_same same_of_sameBit subst_sameBit)
open SpreadMatrixTrace (same row chain pre post flip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Diagonal / Identity Building Blocks & Scalar Sum Helpers -/

def idMat (t : PTm n) : PTm n := diagonal qone t t
def scaleDiag (t : PTm n) : PTm n := diagonal (naturalPoint t) t t

ipra_subst idMat [subst_diagonal, subst_qone]
ipra_subst scaleDiag [subst_diagonal, subst_naturalPoint]

private theorem natural_point_canonical (a : PTm n) :
    Γ ⊢[PRAAx] canonical (naturalPoint a) :=
  canonical_congr (signed_natural a).eqSymm (signed_canonical a zero)

export GaussianIntegerCells (isIntCell_delta integerCells_diagonal point_delta delta_symm_eq)

theorem integerCells_idMat (t : PTm n) : Γ ⊢[PRAAx] integerCells (idMat t) t :=
  integerCells_diagonal isIntCell_qone

theorem integerCells_scaleDiag (t : PTm n) : Γ ⊢[PRAAx] integerCells (scaleDiag t) t :=
  integerCells_diagonal (isIntCell_natural t)

private theorem deltaDF_at (k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (delta (var 1) (var 0) : PTm 2) k x ≐ delta x k := by
  simp only [inst2, subst_delta, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem idMat_same_matId (t : PTm n) :
    Γ ⊢[PRAAx] same (idMat t) (matId t) t t :=
  chain (diagonal_same_matScale_id qone t) (matScale_one _ _ _ (matId_canonical t))

theorem self_adjoint_idMat (m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (idMat m) m m) (idMat m) m m :=
  self_adjoint_diagonal point_one

theorem self_adjoint_scaleDiag (m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (scaleDiag m) m m) (scaleDiag m) m m :=
  self_adjoint_diagonal (point_naturalPoint m)

theorem idMat_gram (t : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (idMat t) (gram (idMat t) t t) t :=
  scalarCellsEqual_of_same _ _ _ (flip (chain (post (idMat t) t (self_adjoint_idMat t))
    (chain (pre (idMat t) t (idMat_same_matId t))
      (rightMap_id_right (idMat t) t t (diagonal_canonical qone t)))))

theorem scaleDiag_mul_id (t : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (scaleDiag t) (idMat t) t) (diagonal (naturalPoint t) t t) t :=
  scalarCellsEqual_of_same _ _ _ (chain (flip (rightMap_same_matrixProduct (scaleDiag t) (idMat t) t))
    (chain (pre (scaleDiag t) t (idMat_same_matId t))
      (rightMap_id_right (scaleDiag t) t t (diagonal_canonical (naturalPoint t) t))))

private theorem neg_natural_succ (v : PTm n) :
    Γ ⊢[PRAAx] qadd (qnegative (naturalPoint v)) (qnegative qone) ≐
      qnegative (naturalPoint (succ v)) := by
  have hL := RationalGaussianEmbedding.negative_congr (signed_natural (Γ := Γ) v).eqSymm
  have hR := RationalGaussianEmbedding.negative_congr (signed_one (Γ := Γ)).eqSymm
  refine (qadd_congr (hL.eqTrans (signed_neg _ _)) (hR.eqTrans (signed_neg _ _))).eqTrans ?_
  refine (signed_add zero v zero one).eqTrans ?_
  refine (signed_congr_parts (zero_add zero) (succ_eq_add_one v).eqSymm).eqTrans ?_
  exact (signed_neg (succ v) zero).eqSymm.eqTrans (RationalGaussianEmbedding.negative_congr (signed_natural _))

theorem sum_const_neg_one (m x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (qnegative qone : PTm 2) m x ≐
      qnegative (naturalPoint m) := by
  ipra_binduct m using [GaussianRationalFiniteSum.subst_sum, subst_qnegative, subst_qone,
    subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      (signed_zero.eqSymm.eqTrans ((signed_neg zero zero).eqSymm.eqTrans
        ((RationalGaussianEmbedding.negative_congr (signed_zero (Γ := Γ))).eqTrans
          (RationalGaussianEmbedding.negative_congr natural_point_zero.eqSymm))))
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
  ipra_table hi hj [primeBlockBody, sel, one, subst_naturalPoint, subst_qnegative, subst_qone]

theorem primeInv_at (p i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred p))
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] cell (primeInv p) i j ≐ qadd (delta i j) qone := by
  ipra_table hi hj [primeInvBody, subst_qadd, subst_delta, subst_qone]

theorem primeInvFrame_at (p r c : PTm n) (hr : Γ ⊢[PRAAx] lt r p)
    (hc : Γ ⊢[PRAAx] lt c (pred p)) :
    Γ ⊢[PRAAx] cell (primeInvFrame p) r c ≐ sel (eqb r (pred p)) qone (delta r c) := by
  ipra_table hr hc [primeInvFrameBody, sel, one, subst_qone, subst_delta]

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

theorem self_adjoint_primeBlock (p : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (primeBlock p) (pred p) (pred p)) (primeBlock p) (pred p) (pred p) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_primeBlock, PTm.subst_pred]
  let q := Syn.shift (Syn.shift p)
  refine (adjoint_at_integerRect (A := primeBlock q) (M := pred q) (N := pred q)
    (integerCells_primeBlock q) hj hi).eqTrans ((primeBlock_at q _ _ hj hi).eqTrans
      (Prf.eqTrans ?_ (primeBlock_at q _ _ hi hj).eqSymm))
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact (sel_one (eqb_of_eq Prf.hyp0.eqSymm)).eqTrans (sel_one (eqb_of_eq Prf.hyp0)).eqSymm
  · exact (sel_zero (eqb_of_ne (Order.ne_symm Prf.hyp0))).eqTrans (sel_zero (eqb_of_ne Prf.hyp0)).eqSymm

theorem self_adjoint_primeInv (p : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (primeInv p) (pred p) (pred p)) (primeInv p) (pred p) (pred p) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_primeInv, PTm.subst_pred]
  let q := Syn.shift (Syn.shift p)
  exact (adjoint_at_integerRect (A := primeInv q) (M := pred q) (N := pred q)
    (integerCells_primeInv q) hj hi).eqTrans ((primeInv_at q _ _ hj hi).eqTrans
      ((qadd_congr (delta_symm_eq _ _) (.eqRefl _)).eqTrans (primeInv_at q _ _ hi hj).eqSymm))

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
  refine (qadd_congr (signed_natural p).eqSymm
      ((RationalGaussianEmbedding.negative_congr (signed_one (Γ := Γ)).eqSymm).eqTrans (signed_neg _ _))).eqTrans ?_
  refine (signed_add p zero zero one).eqTrans ?_
  have hBal : Γ ⊢[PRAAx] (p + zero) + zero ≐ pred p + (zero + one) :=
    (add_zero _).eqTrans ((add_zero p).eqTrans ((hPos.eqTrans (succ_eq_add_one (pred p))).eqTrans
      (congrAdd (.eqRefl _) (zero_add one).eqSymm)))
  exact (signed_congr hBal).eqTrans (signed_natural _)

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
  have hDiffOne := (GaussianRationalNaturalScale.natural_point_difference
    (hPos.eqTrans (succ_eq_add_one _))).eqTrans natural_point_one
  ipra_scope [_,_] _ Δ
  have hCancel : Δ ⊢[PRAAx] qadd (qnegative qone) qone ≐ qzero :=
    (qadd_commutative _ _).eqTrans
    ((qadd_congr (qzero_add qone qone_canonical).eqSymm (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qsub_add_cancel qzero qone qzero_canonical))
  have hFinal := ((qadd_congr (primeBlock_cell_eq_sub hp hi hj) (.eqRefl qone)).eqTrans
    (qadd_associative (qmul (naturalPoint p') (delta (var 1) (var 0))) (qnegative qone) qone)).eqTrans
    ((qadd_congr (.eqRefl _) hCancel).eqTrans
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
  ipra_rw [pw_succ p e] using [subst_scalarCellsEqual, subst_gram]
  exact hEqRaw

theorem ppForm_mul_ppInv {p e : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (ppForm p e) (ppInv p e) (pw p e * pred p))
      (diagonal (naturalPoint (pw p (succ e))) (pw p e * pred p) (pw p e * pred p))
      (pw p e * pred p) := by
  have hProd := matrixProduct_kron_diagonal
    (kron_isKron (Γ := Γ) (scaleDiag (pw p e)) (primeBlock p) (pw p e) (pw p e) (pred p) (pred p))
    (kron_isKron (Γ := Γ) (idMat (pw p e)) (primeInv p) (pw p e) (pw p e) (pred p) (pred p))
    (scaleDiag_mul_id (pw p e)) (primeBlock_mul_inv hp)
  ipra_rw [pw_succ p e] using [subst_scalarCellsEqual, subst_diagonal, subst_naturalPoint]
  exact hProd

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

private theorem primePower_block {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) (e : PTm n) :
    Γ ⊢[PRAAx] inverseBlock (pw p e * pred p) (pw p (succ e)) (ppForm p e) (ppInv p e) (ppInvFrame p e) := by
  have hp1 := le_trans (le_succ_self one) hp
  have hPred := Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp)
  unfold inverseBlock
  ipra_split!
  · exact Common.one_le_mul _ _ (pw_one_le hp1 e) hPred
  · exact pw_one_le hp1 _
  · exact integerCells_ppForm p e
  · exact integerCells_ppInv p e
  · exact ppInv_gram hp
  · exact ppForm_mul_ppInv hp

def iterInvSpec (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  inverseBlock (iterWidth P E k x) (iterModulus P E k x)
    (iterForm P E k x) (iterInv P E k x) (iterInvFrame P E k x)

ipra_subst iterInvSpec [subst_inverseBlock, subst_iterWidth, subst_iterModulus,
  subst_iterForm, subst_iterInv, subst_iterInvFrame]

theorem iter_spec (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] iterInvSpec P E L x := by
  ipra_binduct_upto L using [subst_iterInvSpec]
  · unfold iterInvSpec
    ipra_rw [iterWidth_zero P E x, iterModulus_zero P E x, iterForm_zero P E x, iterInv_zero P E x,
      iterInvFrame_zero P E x] using [subst_inverseBlock]
    refine .andI (le_refl _) (.andI (le_refl _) (.andI (integerCells_idMat one)
      (.andI (integerCells_idMat one) (.andI (idMat_gram one) ?_))))
    have eq : Γ ⊢[PRAAx] scaleDiag one ≐ idMat one := by
      unfold scaleDiag idMat
      ipra_congr! with [natural_point_one] using [subst_diagonal]
    ipra_transport (scaleDiag_mul_id one) with [eq] using [subst_scalarCellsEqual, subst_matrixProduct]
  · ipra_step [ih, hlt] using [subst_iterInvSpec]
    let x1 := Syn.shift x
    have hp : _ ⊢[PRAAx] le two (inst2 P (var 0) x1) := hBases.allOpen.wk2.impE hlt
    unfold iterInvSpec at ih ⊢
    ipra_rw [iterWidth_succ P E (var 0) x1, iterModulus_succ P E (var 0) x1,
      iterForm_succ P E (var 0) x1, iterInv_succ P E (var 0) x1, iterInvFrame_succ P E (var 0) x1]
      using [subst_inverseBlock]
    exact inverseBlock_kron ih (primePower_block hp (inst2 E (var 0) x1))

/-! ## Self-adjoint iterated cyclotomic blocks -/

theorem self_adjoint_ppForm (p e : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (ppForm p e) (pw p e * pred p) (pw p e * pred p))
      (ppForm p e) (pw p e * pred p) (pw p e * pred p) :=
  self_adjoint_kron (kron_isKron _ _ _ _ _ _) (self_adjoint_scaleDiag _) (self_adjoint_primeBlock p)

theorem self_adjoint_ppInv (p e : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (ppInv p e) (pw p e * pred p) (pw p e * pred p))
      (ppInv p e) (pw p e * pred p) (pw p e * pred p) :=
  self_adjoint_kron (kron_isKron _ _ _ _ _ _) (self_adjoint_idMat _) (self_adjoint_primeInv p)

private def iterSelfAdjointBit (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  sameBit (adjoint (iterForm P E k x) (iterWidth P E k x) (iterWidth P E k x))
    (iterForm P E k x) (iterWidth P E k x) (iterWidth P E k x) ≐ one ⋏
  sameBit (adjoint (iterInv P E k x) (iterWidth P E k x) (iterWidth P E k x))
    (iterInv P E k x) (iterWidth P E k x) (iterWidth P E k x) ≐ one

ipra_subst iterSelfAdjointBit [subst_sameBit, subst_adjoint, subst_iterForm, subst_iterInv,
  subst_iterWidth]

private theorem iterSelfAdjointBit_QF (P E : PTm 2) (k x : PTm n) :
    (iterSelfAdjointBit P E k x).QF :=
  ⟨trivial, trivial⟩

private theorem self_adjoint_bit_of_eq {A B m k : PTm n} (ha : Γ ⊢[PRAAx] A ≐ B)
    (hm : Γ ⊢[PRAAx] m ≐ k) (h : Γ ⊢[PRAAx] same (adjoint B k k) B k k) :
    Γ ⊢[PRAAx] sameBit (adjoint A m m) A m m ≐ one := by
  ipra_rw [ha, hm] using [subst_sameBit, subst_adjoint]
  exact sameBit_of_same h

private theorem iterSelfAdjoint_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterSelfAdjointBit P E zero x :=
  .andI (self_adjoint_bit_of_eq (iterForm_zero P E x) (iterWidth_zero P E x) (self_adjoint_idMat one))
    (self_adjoint_bit_of_eq (iterInv_zero P E x) (iterWidth_zero P E x) (self_adjoint_idMat one))

private theorem iterSelfAdjoint_step (P E : PTm 2) (k x : PTm n)
    (hih : Γ ⊢[PRAAx] iterSelfAdjointBit P E k x) :
    Γ ⊢[PRAAx] iterSelfAdjointBit P E (succ k) x := by
  have hW := iterWidth_succ (Γ := Γ) P E k x
  refine .andI (self_adjoint_bit_of_eq (iterForm_succ P E k x) hW ?_)
    (self_adjoint_bit_of_eq (iterInv_succ P E k x) hW ?_)
  · exact self_adjoint_kron (kron_isKron _ _ _ _ _ _) (same_of_sameBit hih.andE₁)
      (self_adjoint_ppForm _ _)
  · exact self_adjoint_kron (kron_isKron _ _ _ _ _ _) (same_of_sameBit hih.andE₂)
      (self_adjoint_ppInv _ _)

theorem self_adjoint_iter (P E : PTm 2) (L x : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (iterForm P E L x) (iterWidth P E L x) (iterWidth P E L x))
        (iterForm P E L x) (iterWidth P E L x) (iterWidth P E L x) ⋏
      same (adjoint (iterInv P E L x) (iterWidth P E L x) (iterWidth P E L x))
        (iterInv P E L x) (iterWidth P E L x) (iterWidth P E L x) := by
  have all : Γ ⊢[PRAAx] .all (iterSelfAdjointBit P E (var 0) (Syn.shift x)) := by
    ipra_qfind (iterSelfAdjointBit_QF _ _ _ _) [subst_iterSelfAdjointBit]
    · exact iterSelfAdjoint_zero P E x
    · exact iterSelfAdjoint_step P E (var 0) (Syn.shift x) Prf.hyp0
  have hL : Γ ⊢[PRAAx] iterSelfAdjointBit P E L x := by
    ipra_simpa_inst [subst_iterSelfAdjointBit] using all.allE L
  exact .andI (same_of_sameBit hL.andE₁) (same_of_sameBit hL.andE₂)

#print axioms idMat_gram
#print axioms scaleDiag_mul_id
#print axioms self_adjoint_iter
#print axioms primeInv_gram
#print axioms primeBlock_mul_inv
#print axioms ppForm_mul_ppInv
#print axioms iter_spec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse
