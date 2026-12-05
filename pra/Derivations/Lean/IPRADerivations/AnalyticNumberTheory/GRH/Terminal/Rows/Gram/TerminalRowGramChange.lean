import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedGram
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-!
# Changing the columns of the terminal weighted Gram matrix

All products use the existing rectangular right-map code. The row weights stay
at their original row indices when the columns are changed.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramChange

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedAdjoint subst_weightedAdjoint weighted_adjoint_at
  weightedGram subst_weightedGram)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_canonical)
open GaussianRationalConjugationFiniteOperations (point_sum pointBody point_body_at)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_one)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalarBody scalar_body_at
  matrixProduct subst_matrixProduct product_lookup)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ordinary adjoint uses constant unit row weight in the existing weighted adjoint. -/
def adjoint (T N K : PTm n) : PTm n := weightedAdjoint (one : PTm 2) T N K zero

ipra_subst adjoint [subst_weightedAdjoint]

theorem adjoint_at (T N K i r : PTm n) (hi : Γ ⊢[PRAAx] lt i K) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] cell (adjoint T N K) i r ≐ point (cell T r i) := by
  have read := weighted_adjoint_at (Γ := Γ) (one : PTm 2) T N K zero hi hr
  have unit : inst2 (one : PTm 2) r zero = (one : PTm n) := by simp [inst2]
  rw [unit] at read
  exact read.eqTrans ((qmul_congr natural_point_one (.eqRefl _)).eqTrans
    ((qmul_commutative qone _).eqTrans (qmul_one_right _ (point_canonical _))))

/-- Taking the weighted adjoint after the original right map reverses its factors. -/
theorem weighted_adjoint_right_map_at (w : PTm 2) (A T b N K x i r : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w (rightMap A T b N K) b K x) i r ≐
      cell (rightMap (adjoint T N K) (weightedAdjoint w A b N x) K N b) i r := by
  let C := adjoint T N K
  let H := weightedAdjoint w A b N x
  let wt := naturalPoint (inst2 w r x)
  let z := scalarData A T r i
  have hi' := hi.shift; have hr' := hr.shift
  refine (weighted_adjoint_at w (rightMap A T b N K) b K x hi hr).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (point_congr (right_map_cell A T b N K r i hr hi))).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (point_sum scalarBody N z)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_multiply (pointBody scalarBody) wt N z).eqSymm.eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ N (pairT wt z) (scalarData C H i r)
    (.allI (.impI ?_))).eqTrans (right_map_cell C H K N b i r hi hr).eqSymm
  simp [Fm.shift, Syn.shift, C, H, wt, z] at hi' hr' ⊢
  refine (multiply_body_at (pointBody scalarBody) _ (var 0) _).eqTrans ?_
  rw [point_body_at]
  exact (qmul_congr (.eqRefl _) ((point_congr (scalar_body_at _ _ _ _ (var 0))).eqTrans (point_mul _ _))).eqTrans
    (((qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)).eqTrans
      ((scalar_body_at _ _ _ _ (var 0)).eqTrans
        (qmul_congr (adjoint_at _ _ _ _ (var 0) hi'.wk Prf.hyp0)
          (weighted_adjoint_at w _ _ _ _ Prf.hyp0 hr'.wk))).eqSymm)

/-- A column change on the original row table induces the corresponding congruence of its Gram. -/
theorem weighted_gram_right_map_at (w : PTm 2) (A T b N K x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (weightedGram w (rightMap A T b N K) b K x) i j ≐
      cell (rightMap (adjoint T N K) (rightMap (weightedGram w A b N x) T N N K) K N K) i j := by
  let B := rightMap A T b N K
  let C := adjoint T N K
  let H := weightedAdjoint w A b N x
  let Q := weightedAdjoint w B b K x
  let L := rightMap C H K N b
  have hi' := hi.shift
  have replaceAdjoint : Γ ⊢[PRAAx] scalarDot Q B b i j ≐ scalarDot L B b i j := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp [Fm.shift, Syn.shift, Q, L, B, C, H] at hi' ⊢
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (weighted_adjoint_right_map_at w _ _ _ _ _ _ _ (var 0) hi'.wk Prf.hyp0) (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ (var 0)).eqSymm)
  have outer := (right_map_cell Q B K b K i j hi hj).eqTrans
    (replaceAdjoint.eqTrans ((right_map_cell L B K b K i j hi hj).eqSymm.eqTrans
      (right_map_assoc_at C H B K N b K i j hi hj)))
  let G := weightedGram w A b N x
  let R := rightMap H B N b K
  let S := rightMap G T N N K
  have hj' := hj.shift
  have replaceProduct : Γ ⊢[PRAAx] scalarDot C R N i j ≐ scalarDot C S N i j := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp [Fm.shift, Syn.shift, C, R, S, G, H, B] at hj' ⊢
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (right_map_assoc_at _ _ _ _ _ _ _ (var 0) _ Prf.hyp0 hj'.wk).eqSymm).eqTrans
        (scalar_body_at _ _ _ _ (var 0)).eqSymm)
  exact outer.eqTrans ((right_map_cell C R K N K i j hi hj).eqTrans
    (replaceProduct.eqTrans (right_map_cell C S K N K i j hi hj).eqSymm))

open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantConjugation (conjugateCells determinant_conjugate)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (value_equal_of_code)

private theorem adjoint_conjugate_cells (T N : PTm n) :
    Γ ⊢[PRAAx] conjugateCells (transpose T N N) (adjoint T N N) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift]
  exact (adjoint_at _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (point_congr (transpose_lookup _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0)).eqSymm

/-- The determinant of the actual unit-weight adjoint is the conjugated original determinant. -/
theorem adjoint_determinant (T N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (adjoint T N N) N ≐ point (scalarDet T N) :=
  (determinant_conjugate _ _ _ (adjoint_conjugate_cells T N)).eqSymm.eqTrans
    (point_congr (scalar_det_transpose T N))

private theorem weighted_gram_square_product_at (w : PTm 2) (A T b N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (weightedGram w (rightMap A T b N N) b N x) i j ≐
      cell (matrixProduct (adjoint T N N) (matrixProduct (weightedGram w A b N x) T N) N) i j := by
  let G := weightedGram w A b N x
  let C := adjoint T N N
  let R := rightMap G T N N N
  let S := matrixProduct G T N
  have hj' := hj.shift
  have eq : Γ ⊢[PRAAx] scalarDot C R N i j ≐ scalarDot C S N i j := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp [Fm.shift, Syn.shift, G, C, R, S] at hj' ⊢
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _)
        ((right_map_cell _ _ _ _ _ (var 0) _ Prf.hyp0 hj'.wk).eqTrans
          (product_lookup _ _ _ (var 0) _ Prf.hyp0 hj'.wk).eqSymm)).eqTrans
        (scalar_body_at _ _ _ _ (var 0)).eqSymm)
  exact (weighted_gram_right_map_at w A T b N N x i j hi hj).eqTrans
    ((right_map_cell C R N N N i j hi hj).eqTrans
      (eq.eqTrans (product_lookup C S N i j hi hj).eqSymm))

private theorem gram_square_product_cells (w : PTm 2) (A T b N x : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (weightedGram w (rightMap A T b N N) b N x)
      (matrixProduct (adjoint T N N) (matrixProduct (weightedGram w A b N x) T N) N) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift]
  exact value_equal_of_code (weighted_gram_square_product_at w _ _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0)

/-- The determinant of the actual weighted Gram after a square column change scales by the
squared modulus of the determinant of that change, with no inverse or rank premise. -/
theorem weighted_gram_change_determinant (w : PTm 2) (A T b N x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap A T b N N) b N x) N ≐
      qmul (qmul (point (scalarDet T N)) (scalarDet T N)) (scalarDet (weightedGram w A b N x) N) := by
  let C := adjoint T N N
  let G := weightedGram w A b N x
  let g := scalarDet G N
  let t := scalarDet T N
  refine (scalar_det_congr _ _ _ (gram_square_product_cells w A T b N x)).eqTrans ?_
  refine (scalar_det_multiply C (matrixProduct G T N) N).eqTrans ?_
  exact (qmul_congr (adjoint_determinant T N) (scalar_det_multiply G T N)).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative g t)).eqTrans (qmul_associative _ _ _).eqSymm)


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramChange
