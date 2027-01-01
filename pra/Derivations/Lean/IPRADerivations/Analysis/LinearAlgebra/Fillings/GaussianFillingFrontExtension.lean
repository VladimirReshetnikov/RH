import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFrontCycle

/-! # A right inverse for eliminating the last row of a branching input

Insert a zero column before the input and append the row (1,0,…,0).
Elimination with this row as pivot leaves every old entry unchanged
as a Gaussian rational value. The resulting filling vector agrees
literally, including at noncanonical input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.Table (table_ext sameCells sameList)
open GaussianColumnElimination (scaled_column)
open GaussianFillingAction (identityInputs identityInputs_at sameValues value_equal columns_valid
  columns initialFilling operator vector vector_at subst_vector)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr recode_canonical)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadMatrixTrace (same row chain)
open TerminalFillingDiagramRows (decoded_valid)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k i j d A D : PTm n}

private def frontBody : PTm 3 :=
  below (var 0) (sndT (var 2))
    (below zero (var 1) (cell (fstT (var 2)) (var 0) (pred (var 1))) qzero)
    (delta (var 1) zero)

def front (W m : PTm n) := table frontBody (succ m) (succ m) (pairT W m)

ipra_subst front

theorem front_at (W : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (front W m) i j ≐
      below i m (below zero j (cell W i (pred j)) qzero) (delta j zero) := by
  ipra_table hi hj [frontBody,subst_delta,subst_below,subst_cell]

theorem front_pivot (W m : PTm n) : Γ ⊢[PRAAx] cell (front W m) m zero ≐ qone :=
  (front_at W (Order.lt_succ_of_le (le_refl m)) (Common.one_le_succ m)).eqTrans
    ((of_le _ _ (le_refl m)).eqTrans (delta_equal _ _ (.eqRefl _)))

theorem front_first_zero (W : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (front W m) i zero ≐ qzero :=
  (front_at W (Order.lt_succ_of_le (le_of_lt hi)) (Common.one_le_succ m)).eqTrans
    ((of_lt _ _ hi).eqTrans (of_le _ _ (le_refl zero)))

theorem front_interior (W : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (front W m) i (succ j) ≐ cell W i j := by
  refine (front_at W (Order.lt_succ_of_le (le_of_lt hi)) (Order.lt_succ_of_le hj)).eqTrans
    ((of_lt _ _ hi).eqTrans ((of_lt _ _ (Common.one_le_succ j)).eqTrans ?_))
  ipra_rw [pred_succ] using [subst_cell]

theorem front_last_zero (W : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (front W m) m (succ j) ≐ qzero :=
  (front_at W (Order.lt_succ_of_le (le_refl m)) (Order.lt_succ_of_le hj)).eqTrans
    ((of_le _ _ (le_refl m)).eqTrans
      (delta_unequal _ _ (Order.ne_symm (Common.ne_of_lt (Common.one_le_succ j)))))

private theorem front_id_at (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (front (matId m) m) i j ≐ cell (GaussianFrontCycle.matrix m) i j := by
  ipra_cases zero_or_succ j as [z,s] with [hi,hj]
  · ipra_rw [z] using [subst_cell]
    ipra_cases Order.lt_succ_cases hi as [a,b]
    · exact (front_first_zero _ a).eqTrans (GaussianFrontCycle.first_zero a).eqSymm
    · ipra_rw [b] using [subst_cell]
      exact (front_pivot _ _).eqTrans (GaussianFrontCycle.pivot _).eqSymm
  · have c : _ ⊢[PRAAx] lt (pred j) m := le_congr s (.eqRefl _) (Order.le_of_lt_succ hj)
    ipra_rw [s] using [subst_cell]
    ipra_cases Order.lt_succ_cases hi as [a,b] with [c]
    · exact ipra_chain [front_interior _ a c,matId_at _ _ _ a c,← GaussianFrontCycle.interior a c]
    · ipra_rw [b] using [subst_cell]
      exact (front_last_zero _ c).eqTrans (GaussianFrontCycle.last_zero c).eqSymm

theorem front_id (m : PTm n) : Γ ⊢[PRAAx] front (matId m) m ≐ GaussianFrontCycle.matrix m := by
  have h : Γ ⊢[PRAAx] sameCells (front (matId m) m) (GaussianFrontCycle.matrix m) (succ m) (succ m) := by
    unfold sameCells sameList
    ipra_enter [hi,hj] using [subst_front,subst_matId,GaussianFrontCycle.subst_matrix,subst_entry]
    exact front_id_at hi hj
  exact table_ext _ _ _ _ _ _ h

theorem front_next_at (W : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (nextColumns (transform (front W m) m) m) i j ≐ recode (cell W i j) := by
  refine (nextColumns_at _ hi hj).eqTrans ((scaled_column (front W m) (entry (front W m) m)
    (Order.lt_succ_of_le (le_of_lt hi)) (Order.lt_succ_of_le hj)
    (Order.ne_symm (Common.ne_of_lt (Common.one_le_succ j)))).eqTrans ?_)
  refine (qsub_congr (qmul_congr (front_pivot W m) (front_interior W hi hj))
    (qmul_congr (front_last_zero W hj) (front_first_zero W hi))).eqTrans ?_
  ipra_gauss_eq

private def frontInputBody : PTm 2 :=
  front (entry (sndT (var 1)) (var 0)) (dimension (entry (fstT (var 1)) (var 0)))

def frontInputs (A W d : PTm n) := sequence frontInputBody d (pairT A W)

ipra_subst frontInputs

theorem frontInputs_at (A W : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (frontInputs A W d) k ≐ front (entry W k) (dimension (entry A k)) := by
  ipra_seq hk [frontInputBody,subst_front,subst_entry,subst_dimension]

theorem frontInputs_id (A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (frontInputs A (identityInputs A d) d) k ≐
      GaussianFrontCycle.matrix (dimension (entry A k)) := by
  ipra_rw [frontInputs_at _ _ hk,identityInputs_at _ hk,front_id] using [subst_front]

theorem frontInputs_pivot (A W : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] cell (entry (frontInputs A W d) k) (dimension (entry A k)) zero ≐ qone := by
  ipra_rw [frontInputs_at _ _ hk,front_pivot] using [subst_cell]

theorem frontInputs_next_at (A W : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry A k))) :
    Γ ⊢[PRAAx] cell (entry (nextInputs A (transformed A (frontInputs A W d) d) d) k) i j ≐
      recode (cell (entry W k) i j) := by
  ipra_rw [nextInputs_at _ _ hk,transformed_at _ _ hk,frontInputs_at _ _ hk]
    using [subst_cell,subst_nextColumns,subst_transform]
  exact front_next_at _ hi hj

theorem frontInputs_next_canonical (A W : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry A k)))
    (hc : Γ ⊢[PRAAx] canonical (cell (entry W k) i j)) :
    Γ ⊢[PRAAx] cell (entry (nextInputs A (transformed A (frontInputs A W d) d) d) k) i j ≐
      cell (entry W k) i j :=
  (frontInputs_next_at A W hk hi hj).eqTrans (recode_eq _ hc)

theorem front_sameValues (A W d : PTm n) :
    Γ ⊢[PRAAx] sameValues A (nextInputs A (transformed A (frontInputs A W d) d) d) W d := by
  unfold sameValues scalarCellsEqual scalarRowEqual
  ipra_enter [hk,hi,hj] using [subst_frontInputs,subst_transformed,subst_nextInputs,subst_dimension,
    subst_entry,subst_cell,subst_valueEqual]
  exact equal_values_of_recode_equal _ _ ((recode_congr (frontInputs_next_at _ _ hk hi hj)).eqTrans
    (recode_eq _ (recode_canonical _)))

theorem front_vector (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d) :
    Γ ⊢[PRAAx] same (vector A (nextInputs A (transformed A (frontInputs A W d) d) d) d)
      (vector A W d) (retainedFillingCount A d) one := by
  unfold same row
  ipra_enter [hi,hj] with [ha] using [subst_fillingValid,subst_frontInputs,subst_transformed,
    subst_nextInputs,subst_vector,subst_retainedFillingCount,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [vector_at _ _ _ hi,value_equal (front_sameValues _ _ _)
    (decoded_valid _ _ _ ha) (columns_valid _ _ ha),← vector_at _ _ _ hi]

theorem front_action (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (drop : Γ ⊢[PRAAx] dropped A D d) (init : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d) :
    let R := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (operator A (transformed A (frontInputs A W d) d) d)
      (branchSeed A D d) R R one) (vector A W d) R one :=
  chain (tail_action _ ha b r drop init) (front_vector W ha)

#print axioms subst_front
#print axioms front_at
#print axioms front_pivot
#print axioms front_first_zero
#print axioms front_interior
#print axioms front_last_zero
#print axioms front_id_at
#print axioms front_id
#print axioms front_next_at
#print axioms subst_frontInputs
#print axioms frontInputs_at
#print axioms frontInputs_id
#print axioms frontInputs_pivot
#print axioms frontInputs_next_at
#print axioms frontInputs_next_canonical
#print axioms front_sameValues
#print axioms front_vector
#print axioms front_action

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
