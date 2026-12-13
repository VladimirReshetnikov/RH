import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDiagonal

/-! Off-diagonal vanishing and inverse equations persist under
tensor product. Neither assertion needs a positive lower bound
on either factor dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

variable {m D : PTm n}

private theorem separate (hi : Γ ⊢[PRAAx] lt i (m*u))
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) (e : Γ ⊢[PRAAx] quo i u ≐ quo j u) :
    Γ ⊢[PRAAx] neg (rem i u ≐ rem j u) := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ i) hi))
  have l := (div_mod_at (x := i) pos).andE₁
  have r := (div_mod_at (x := j) pos).andE₁
  exact .impI (ne.wk.impE (l.wk.eqTrans
    ((congrAdd (congrMul (.eqRefl _) e.wk) Prf.hyp0).eqTrans r.wk.eqSymm)))

theorem tensor_diagonal (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (l : Γ ⊢[PRAAx] diagonalOnly A m) (r : Γ ⊢[PRAAx] diagonalOnly B u) :
    Γ ⊢[PRAAx] diagonalOnly X (m*u) := by
  unfold diagonalOnly apartRow
  ipra_enter [hi,hj,ne] with [h,l,r] using [subst_isKron,subst_diagonalOnly,subst_cell]
  ipra_scope [a,b] sh Δ shifting [u]
  have x := flat_sides hi
  have y := flat_sides hj
  refine (isKron_at h hi hj).eqTrans ?_
  ipra_cases (eq_or_ne_nat (quo a u') (quo b u')) as [e,g] with [hi,hj,ne,x,y,l,r]
  · have z := diagonal_at r x.andE₂ y.andE₂ (separate hi ne e)
    exact (qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _)
  · have z := diagonal_at l x.andE₁ y.andE₁ g
    exact (qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem tensor_inverse (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (g : Γ ⊢[PRAAx] isKron Y C D m m u u)
    (l : Γ ⊢[PRAAx] same (rightMap A C m m m) (matId m) m m)
    (r : Γ ⊢[PRAAx] same (rightMap B D u u u) (matId u) u u) :
    Γ ⊢[PRAAx] same (rightMap X Y (m*u) (m*u) (m*u)) (matId (m*u)) (m*u) (m*u) := by
  have a := tensor_congr (tensor_product h g) (same_refl _ _ _) (flip l) (flip r)
  have b := tensor_id (Γ := Γ) m u
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [a,b] using [subst_isKron,subst_rightMap,subst_matId]
  exact (isKron_at a hi hj).eqTrans (isKron_at b hi hj).eqSymm

#print axioms tensor_diagonal
#print axioms tensor_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
