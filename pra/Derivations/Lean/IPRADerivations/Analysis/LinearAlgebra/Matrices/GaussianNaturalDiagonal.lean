import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarListedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Core.LogicTactics

/-! # Natural diagonal weights on rectangular Gaussian matrices -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianIntegerCell (isIntCell_natural isIntCell_qmul isIntCell_congr subst_isIntCell)
open GaussianIntegerCells (integerRect integerRow isIntCell_delta adjoint_at_integerRect)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_scale_of)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId rightMap_id_left_at)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k i j : PTm n}

namespace GaussianScalarListedDiagonal

theorem left_rect (L X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (rightMap (diagonal L m) X m m k) i j ≐ qmul (entry L i) (cell X i j) := by
  have e := (right_map_cell (matId m) X _ _ _ _ _ hi hj).eqSymm.eqTrans
    (rightMap_id_left_at _ _ _ _ _ hi hj)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qmul_congr (.eqRefl _) e).eqTrans (qmul_recode_right _ _)))
  refine sum_scale_of ?_
  ipra_enter [hr] with [hi] using [subst_scalarData,subst_matId,subst_diagonal,subst_entry]
  refine (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (cell_at _ _ _ _ hi hr) (.eqRefl _)).eqTrans ?_)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) ((qmul_congr
    (matId_at _ _ _ hi hr).eqSymm (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))
  ipra_gauss_eq

#print axioms left_rect

end GaussianScalarListedDiagonal

namespace GaussianNaturalDiagonal

open GaussianScalarListedDiagonal (diagonal subst_diagonal cell_at left_rect)

def weights (f : PTm 2) (m x : PTm n) := sequence (naturalPoint f) m x
def matrix (f : PTm 2) (m x : PTm n) := diagonal (weights f m x) m

ipra_subst [weights,matrix]

theorem weight_at (f : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (weights f m x) i ≐ naturalPoint (inst2 f i x) := by
  simpa only [weights,inst2,subst_naturalPoint] using sequence_decode (naturalPoint f) (x := x) hi

theorem left_at (f : PTm 2) (x X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (rightMap (matrix f m x) X m m k) i j ≐
      qmul (naturalPoint (inst2 f i x)) (cell X i j) :=
  (left_rect _ _ hi hj).eqTrans (qmul_congr (weight_at f x hi) (.eqRefl _))

theorem at_cell (f : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix f m x) i j ≐ qmul (delta i j) (naturalPoint (inst2 f i x)) :=
  (cell_at _ _ _ _ hi hj).eqTrans (qmul_congr (.eqRefl _) (weight_at f x hi))

theorem integer (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] integerRect (matrix f m x) m m := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_isIntCell,subst_cell,subst_matrix]
  exact isIntCell_congr (at_cell f _ hi hj).eqSymm
    (isIntCell_qmul (isIntCell_delta _ _) (isIntCell_natural _))

theorem off_diagonal (f : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (matrix f m x) i j ≐ qzero :=
  (at_cell f x hi hj).eqTrans
    ((qmul_congr (delta_unequal _ _ ne) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem self_adjoint (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (matrix f m x) m m) (matrix f m x) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_cell,subst_adjoint,subst_matrix]
  ipra_scope [i,j] sh Δ shifting [m,x]
  refine (adjoint_at_integerRect (integer f m' x') hj hi).eqTrans ?_
  ipra_cases (eq_or_ne i j) as [eq,ne] with [hi,hj]
  · exact entry_congr (entry_congr (.eqRefl _) eq.eqSymm) eq
  · exact (off_diagonal f x' hj hi (.impI (ne.wk.impE Prf.hyp0.eqSymm))).eqTrans
      (off_diagonal f x' hi hj ne).eqSymm

#print axioms subst_weights
#print axioms subst_matrix
#print axioms weight_at
#print axioms left_at
#print axioms at_cell
#print axioms integer
#print axioms off_diagonal
#print axioms self_adjoint

end GaussianNaturalDiagonal

end LeanProofs.IPRA.Analysis
