import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixAverage

/-! # Rectangular sums of Gaussian matrices

Every entry of the result is the Gaussian rational sum of the entries
at that position. Taking the two coordinates recovers the rational
matrix addition law after realification. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalAlgebra (add_congr)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matAdd subst_matAdd matAdd_at)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (embed_zero)
open RationalGaussianProduct (project project_at subst_project)
open RationalGaussianRealPart (real_zero real_add)
open RationalGreedySubspaceSelection (matSumCellBody)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)
open RationalRealification (realify_zero realify_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k i j : PTm n}

def matrixSum (F : PTm 2) (N y m k : PTm n) :=
  table (GaussianRationalFiniteSum.sum (matSumCellBody F) (fstT (var 2))
    (pairT (sndT (var 2)) (pairT (var 0) (var 1)))) m k (pairT N y)

ipra_subst matrixSum [subst_table,subst_pairT]

theorem matrixSum_at (F : PTm 2) (N y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrixSum F N y m k) i j ≐
      GaussianRationalFiniteSum.sum (matSumCellBody F) N (pairT y (pairT i j)) := by
  have h := table_lookup (Γ := Γ)
    (GaussianRationalFiniteSum.sum (matSumCellBody F) (fstT (var 2))
      (pairT (sndT (var 2)) (pairT (var 0) (var 1))))
    m k (pairT N y) i j hi hj
  simp only [GaussianRationalFiniteSum.subst_sum,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h
  refine h.eqTrans ?_
  ipra_pair_simp using [GaussianRationalFiniteSum.subst_sum,subst_pairT]

theorem matrixSum_zero_at (F : PTm 2) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrixSum F zero y m k) i j ≐ qzero :=
  (matrixSum_at F zero y hi hj).eqTrans (GaussianRationalFiniteSum.sum_zero _ _)

theorem matrixSum_succ_at (F : PTm 2) (N y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrixSum F (succ N) y m k) i j ≐
      qadd (cell (matrixSum F N y m k) i j) (cell (inst2 F N y) i j) :=
  ipra_chain [matrixSum_at F (succ N) y hi hj, GaussianRationalFiniteSum.sum_succ _ _ _,
    qadd_congr (matrixSum_at F N y hi hj).eqSymm (matSumCellBody_at F N y i j)]

theorem realified_matrixSum_zero (F : PTm 2) (y m k : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (matrixSum F zero y m k) m k)
      (zeroMat (m*two) (k*two)) (m*two) (k*two) := by
  refine matEq_trans (realified_of_parts ?_) (realify_zero _ _)
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_cell,subst_rationalEq,subst_zeroMat,subst_matrixSum,subst_fstT,subst_sndT]
  ipra_scope [_,_] _ _ shifting [y]
  have z := matrixSum_zero_at F y' hi hj
  have w := zeroMat_at _ _ _ _ hi hj
  exact .andI (rationalEq_of_eq (w.eqTrans ((congrFst z).eqTrans real_zero).eqSymm))
    (rationalEq_of_eq (w.eqTrans ((congrSnd (z.eqTrans embed_zero.eqSymm)).eqTrans (snd_pair _ _)).eqSymm))

theorem realified_matrixSum_succ (F : PTm 2) (N y m k : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (matrixSum F (succ N) y m k) m k)
      (matAdd (realified (matrixSum F N y m k) m k)
        (realified (inst2 F N y) m k) (m*two) (k*two)) (m*two) (k*two) := by
  refine matEq_trans (realified_of_parts ?_) (matEq_symm (realify_add _ _ _ _ _ _))
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_cell,subst_rationalEq,subst_matAdd,subst_matrixSum,
    subst_project,subst_imaginary,subst_inst2,subst_fstT,subst_sndT]
  ipra_scope [_,_] _ _ shifting [N,y]
  have e := matrixSum_succ_at F N' y' hi hj
  apply Prf.andI
  · exact rationalEq_of_eq (ipra_chain [matAdd_at _ _ _ _ _ _ hi hj,
      add_congr (project_at _ hi hj) (project_at _ hi hj), (real_add _ _).eqSymm, (congrFst e).eqSymm])
  · exact rationalEq_of_eq (ipra_chain [matAdd_at _ _ _ _ _ _ hi hj,
      add_congr (imaginary_at _ hi hj) (imaginary_at _ hi hj), (snd_pair _ _).eqSymm, (congrSnd e).eqSymm])

#print axioms subst_matrixSum
#print axioms matrixSum_at
#print axioms matrixSum_zero_at
#print axioms matrixSum_succ_at
#print axioms realified_matrixSum_zero
#print axioms realified_matrixSum_succ

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
