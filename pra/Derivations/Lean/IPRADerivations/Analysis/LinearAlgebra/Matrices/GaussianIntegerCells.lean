import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianIntegerDescent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPrimeDivisibility

/-! # Real integer entries of coded Gaussian matrices

Work with rectangular matrices, then specialize to square tables. Keeping
the original square formula explicit lets existing derivations unfold
integerCells and integerRow together. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCells

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup subst_diagonal weight_upper)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point)
open GaussianIntegerCell
  (isIntCell subst_isIntCell isIntCell_congr isIntCell_qnegative isIntCell_qadd isIntCell_qmul isIntCell_sum
   isIntCell_point isIntCell_qone isIntCell_qzero isIntCell_of_mul_pow_isIntCell_and_qIntegral
   canonical_of_isIntCell isIntCell_represents_native)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums
  (scalarBody scalar_body_at matrixProduct product_lookup subst_scalarData subst_matrixProduct)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open RationalPrimeDivisibility
  (matIntegral subst_matIntegral matDivisible_at matDivisible matDivisibleRow qIntegral qDivisible_of_represents)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedMatrixAlgebra
  (canonicalCells canonical_at canonical_of_same rightMap_canonical matAdd matAdd_at subst_matAdd
   matSub matSub_at subst_matSub subst_canonicalCells matScale matScale_at subst_matScale matId matId_at subst_matId)
open SpreadMatrixTrace (same row read flip subst_same)
open SpreadNeighborPullAdjoint (double_adjoint_at)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerRow (A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ isIntCell (cell (Syn.shift A) (Syn.shift i) (var 0)))

def integerRect (A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ integerRow (Syn.shift A) (Syn.shift N) (var 0))

def integerCells (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integerRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst integerRow [Syn.subst_shift, Syn.shift_subst, subst_isIntCell, subst_cell]
ipra_subst integerRect [Syn.subst_shift, Syn.shift_subst, subst_integerRow]
ipra_subst integerCells [Syn.subst_shift, Syn.shift_subst, subst_integerRow]

theorem integerRect_at {A M N i j : PTm n} (h : Γ ⊢[PRAAx] integerRect A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] isIntCell (cell A i j) := by
  have r : Γ ⊢[PRAAx] integerRow A N i := by
    ipra_elim h at i with [hi] using [integerRect]
  ipra_elim r at j with [hj] using [integerRow]

theorem canonicalCells_of_integerRect {A M N : PTm n} (h : Γ ⊢[PRAAx] integerRect A M N) :
    Γ ⊢[PRAAx] canonicalCells A M N := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] with [h] using [subst_integerRect, subst_cell]
  exact canonical_of_isIntCell (integerRect_at h hi hj)

theorem integerRect_of_same {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] same A B M N) (hB : Γ ⊢[PRAAx] integerRect B M N) :
    Γ ⊢[PRAAx] integerRect A M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [h, hB] using [subst_same, subst_integerRect, subst_cell]
  exact isIntCell_congr (read h hi hj).eqSymm (integerRect_at hB hi hj)

theorem integerRect_matAdd {A B M N : PTm n}
    (hA : Γ ⊢[PRAAx] integerRect A M N) (hB : Γ ⊢[PRAAx] integerRect B M N) :
    Γ ⊢[PRAAx] integerRect (matAdd A B M N) M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_integerRect, subst_matAdd, subst_cell]
  exact isIntCell_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (integerRect_at hA hi hj) (integerRect_at hB hi hj))

theorem integerRect_matSub {A B M N : PTm n}
    (hA : Γ ⊢[PRAAx] integerRect A M N) (hB : Γ ⊢[PRAAx] integerRect B M N) :
    Γ ⊢[PRAAx] integerRect (matSub A B M N) M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_integerRect, subst_matSub, subst_cell]
  exact isIntCell_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (integerRect_at hA hi hj) (isIntCell_qnegative (integerRect_at hB hi hj)))

theorem integerRect_matScale {c A M N : PTm n}
    (hc : Γ ⊢[PRAAx] isIntCell c) (hA : Γ ⊢[PRAAx] integerRect A M N) :
    Γ ⊢[PRAAx] integerRect (matScale c A M N) M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hc, hA] using [subst_isIntCell, subst_integerRect, subst_matScale, subst_cell]
  exact isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qmul hc (integerRect_at hA hi hj))

theorem adjoint_at_integerRect {A M N i j : PTm n}
    (hA : Γ ⊢[PRAAx] integerRect A M N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint A M N) j i ≐ cell A i j :=
  (adjoint_at A M N i j hi hj).eqTrans (isIntCell_point (integerRect_at hA hi hj))

theorem integerRect_adjoint {A M N : PTm n} (hA : Γ ⊢[PRAAx] integerRect A M N) :
    Γ ⊢[PRAAx] integerRect (adjoint A M N) N M := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hA] using [subst_integerRect, subst_adjoint, subst_cell]
  exact isIntCell_congr (adjoint_at_integerRect hA hj hi).eqSymm (integerRect_at hA hj hi)

theorem integerRect_rightMap {A B M K N : PTm n}
    (hA : Γ ⊢[PRAAx] integerRect A M K) (hB : Γ ⊢[PRAAx] integerRect B K N) :
    Γ ⊢[PRAAx] integerRect (rightMap A B M K N) M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_isIntCell, subst_cell, subst_rightMap]
  refine isIntCell_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  refine isIntCell_sum scalarBody _ _ ?_
  ipra_enter [hk] with [hi, hj, hA, hB] using [subst_isIntCell, subst_scalarData, subst_inst2]
  refine isIntCell_congr (scalar_body_at _ _ _ _ (var 0)).eqSymm ?_
  exact isIntCell_qmul (integerRect_at hA hi hk) (integerRect_at hB hk hj)

theorem adjoint_adjoint_canonical {X M N : PTm n}
    (hX : Γ ⊢[PRAAx] canonicalCells X M N) :
    Γ ⊢[PRAAx] same (adjoint (adjoint X M N) N M) X M N := by
  unfold same row
  ipra_enter [hi, hj] with [hX] using [subst_adjoint, subst_canonicalCells]
  exact (double_adjoint_at _ _ _ _ _ hi hj).eqTrans (recode_eq _ (canonical_at hX hi hj))

theorem qIntegral_of_isIntCell {p q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qIntegral p q := by
  refine qDivisible_of_represents hp (canonical_of_isIntCell hq) (le_refl one)
    (not_dvd_one hp.andE₁) ?_ ?_ (isIntCell_represents_native hq)
  all_goals exact (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)

theorem matIntegral_of_integerRect {p A M N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integerRect A M N) :
    Γ ⊢[PRAAx] matIntegral p A M N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha] using [subst_prime, subst_integerRect]
  exact qIntegral_of_isIntCell hp (integerRect_at ha hi hj)

theorem integerRect_of_matScale_pow_and_matIntegral {p e A M N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hCan : Γ ⊢[PRAAx] canonicalCells A M N)
    (hScaled : Γ ⊢[PRAAx] integerRect (matScale (naturalPoint (pw p e)) A M N) M N)
    (hLoc : Γ ⊢[PRAAx] matIntegral p A M N) :
    Γ ⊢[PRAAx] integerRect A M N := by
  unfold integerRect integerRow
  ipra_enter [hi, hj] with [hp, hCan, hScaled, hLoc]
    using [subst_prime, subst_canonicalCells, subst_integerRect, subst_matScale,
      subst_naturalPoint, subst_ap2, subst_matIntegral, subst_cell]
  have hc := isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj) (integerRect_at hScaled hi hj)
  exact isIntCell_of_mul_pow_isIntCell_and_qIntegral hp (canonical_at hCan hi hj)
    hc (matDivisible_at hLoc hi hj)

/-! ## Dimension transport -/

theorem same_congr_dim {A B M1 M2 N1 N2 : PTm n}
    (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same A B M1 N1) : Γ ⊢[PRAAx] same A B M2 N2 := by
  ipra_rw [← hM, ← hN] using [subst_same]
  exact h

theorem self_adjoint_congr_dim {A N1 N2 : PTm n} (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same (adjoint A N1 N1) A N1 N1) :
    Γ ⊢[PRAAx] same (adjoint A N2 N2) A N2 N2 := by
  ipra_rw [← hN] using [subst_same, subst_adjoint]
  exact h

theorem rightMap_scale_id_congr {A B δ1 δ2 N1 N2 : PTm n}
    (hδ : Γ ⊢[PRAAx] δ1 ≐ δ2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same (rightMap A B N1 N1 N1) (matScale δ1 (matId N1) N1 N1) N1 N1) :
    Γ ⊢[PRAAx] same (rightMap A B N2 N2 N2) (matScale δ2 (matId N2) N2 N2) N2 N2 := by
  ipra_rw [← hN, ← hδ] using [subst_same, subst_rightMap, subst_matScale, subst_matId]
  exact h

theorem matIntegral_congr_dim {p A M1 M2 N1 N2 : PTm n}
    (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] matIntegral p A M1 N1) :
    Γ ⊢[PRAAx] matIntegral p A M2 N2 := by
  ipra_rw [← hM, ← hN] using [subst_matIntegral]
  exact h

/-! ## Square matrices -/

theorem integerCells_at {A m i j : PTm n} (h : Γ ⊢[PRAAx] integerCells A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] isIntCell (cell A i j) :=
  integerRect_at (A := A) (M := m) (N := m) h hi hj

theorem integerCells_congr {A1 A2 m1 m2 : PTm n}
    (hA : Γ ⊢[PRAAx] A1 ≐ A2) (hm : Γ ⊢[PRAAx] m1 ≐ m2)
    (h : Γ ⊢[PRAAx] integerCells A1 m1) : Γ ⊢[PRAAx] integerCells A2 m2 := by
  ipra_rw [← hA, ← hm] using [subst_integerCells]
  exact h

theorem integerCells_congr_dim {A m1 m2 : PTm n}
    (hm : Γ ⊢[PRAAx] m1 ≐ m2) (h : Γ ⊢[PRAAx] integerCells A m1) :
    Γ ⊢[PRAAx] integerCells A m2 :=
  integerCells_congr (.eqRefl A) hm h

theorem canonicalCells_of_integerCells {A m : PTm n}
    (h : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] canonicalCells A m m :=
  canonicalCells_of_integerRect (A := A) (M := m) (N := m) h

theorem integerCells_congr_same {A B m : PTm n}
    (hSame : Γ ⊢[PRAAx] same A B m m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells A m :=
  integerRect_of_same hSame hB

theorem integerCells_matAdd {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (matAdd A B m m) m :=
  integerRect_matAdd (A := A) (B := B) (M := m) (N := m) hA hB

theorem integerCells_matSub {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (matSub A B m m) m :=
  integerRect_matSub (A := A) (B := B) (M := m) (N := m) hA hB

theorem integerCells_matScale {c A m : PTm n}
    (hc : Γ ⊢[PRAAx] isIntCell c) (hA : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] integerCells (matScale c A m m) m :=
  integerRect_matScale (A := A) (M := m) (N := m) hc hA

theorem integerCells_adjoint {A m : PTm n} (hA : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] integerCells (adjoint A m m) m :=
  integerRect_adjoint (A := A) (M := m) (N := m) hA

theorem integerCells_rightMap {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (rightMap A B m m m) m :=
  integerRect_rightMap (A := A) (B := B) (M := m) (K := m) (N := m) hA hB

theorem integerCells_pull {G X N : PTm n}
    (hG : Γ ⊢[PRAAx] integerCells G N) (hX : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] integerCells (pull G X N) N :=
  integerCells_rightMap (integerCells_adjoint hX) (integerCells_rightMap hG hX)

theorem isIntCell_delta (a b : PTm n) : Γ ⊢[PRAAx] isIntCell (delta a b) := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact isIntCell_congr (delta_equal _ _ Prf.hyp0).eqSymm isIntCell_qone
  · exact isIntCell_congr (delta_unequal _ _ Prf.hyp0).eqSymm isIntCell_qzero

theorem point_delta (a b : PTm n) : Γ ⊢[PRAAx] point (delta a b) ≐ delta a b :=
  isIntCell_point (isIntCell_delta a b)

theorem delta_symm_eq (a b : PTm n) : Γ ⊢[PRAAx] delta a b ≐ delta b a := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans (delta_equal _ _ Prf.hyp0.eqSymm).eqSymm
  · exact (delta_unequal _ _ Prf.hyp0).eqTrans
      (delta_unequal _ _ (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))).eqSymm

theorem integerCells_diagonal {c m : PTm n} (hc : Γ ⊢[PRAAx] isIntCell c) :
    Γ ⊢[PRAAx] integerCells (diagonal c m m) m := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hc] using [subst_isIntCell, subst_cell, subst_diagonal]
  let c' := Syn.shift (Syn.shift c)
  let m' := Syn.shift (Syn.shift m)
  have hCell := (diagonal_lookup c' m' m' (var 1) (var 0) hi hj).eqTrans
    (qmul_congr (.eqRefl _) (weight_upper c' m' (var 1) hi))
  exact isIntCell_congr hCell.eqSymm (isIntCell_qmul (isIntCell_delta _ _) hc)

theorem integerCells_matId (u : PTm n) : Γ ⊢[PRAAx] integerCells (matId u) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_matId,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matId_at _ _ _ hi hj).eqSymm (isIntCell_delta _ _)

theorem rightMap_same_matrixProduct (A B m : PTm n) :
    Γ ⊢[PRAAx] same (rightMap A B m m m) (matrixProduct A B m) m m := by
  unfold same row
  ipra_enter [hi, hj] using [subst_rightMap, subst_matrixProduct]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (product_lookup _ _ _ _ _ hi hj).eqSymm

theorem matrixProduct_canonical (A B m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (matrixProduct A B m) m m :=
  canonical_of_same (flip (rightMap_same_matrixProduct A B m)) (rightMap_canonical A B m m m)

theorem integerCells_matrixProduct {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (matrixProduct A B m) m :=
  integerCells_congr_same (flip (rightMap_same_matrixProduct A B m)) (integerCells_rightMap hA hB)

theorem matIntegral_of_integerCells {p M m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] integerCells M m) :
    Γ ⊢[PRAAx] matIntegral p M m m :=
  matIntegral_of_integerRect hp hM

theorem integerCells_of_matScale_pow_and_matIntegral {p e A N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hCan : Γ ⊢[PRAAx] canonicalCells A N N)
    (hScaled : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (pw p e)) A N N) N)
    (hLoc : Γ ⊢[PRAAx] matIntegral p A N N) :
    Γ ⊢[PRAAx] integerCells A N :=
  integerRect_of_matScale_pow_and_matIntegral (e := e) hp hCan hScaled hLoc

#print axioms integerRect_rightMap
#print axioms integerCells_matrixProduct
#print axioms integerCells_pull
#print axioms integerCells_of_matScale_pow_and_matIntegral

end LeanProofs.IPRA.Analysis.GaussianIntegerCells
