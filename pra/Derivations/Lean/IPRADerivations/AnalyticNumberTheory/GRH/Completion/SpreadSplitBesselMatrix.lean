import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselEnergy

/-! Normalize each diagonal entry by the number of source
coordinates. Keep the tabulated off-diagonal amplitudes
unchanged. The trace is exactly the supplied scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul canonical)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_sum weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open SpreadMatrixTrace (tr diagonal_at subst_tr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry : PTm 3 :=
  let u := var 2
  RationalArithmetic.select (eqb (var 0) (var 1)) (cell (fstT u) (var 0) (var 1)) (sndT u)

def diagonalValue (d v : PTm n) := qmul (weight one one d) v

def matrix (A d v : PTm n) :=
  GaussianRationalFiberVandermonde.table entry d d (pairT A (diagonalValue d v))

ipra_subst diagonalValue [GaussianRationalRiemannRefinement.subst_weight]
ipra_subst matrix

theorem entry_at (A d v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (matrix A d v) i j ≐
      RationalArithmetic.select (eqb i j) (cell A i j) (diagonalValue d v) := by
  refine (table_lookup entry _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,entry,subst_cell,RationalArithmetic.subst_select,subst_diagonalValue]

theorem separate (A d v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (matrix A d v) i j ≐ cell A i j :=
  (entry_at _ _ _ _ _ hi hj).eqTrans (RationalArithmetic.select_zero _ _ _ (eqb_of_ne h))

theorem diagonal (A d v i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] cell (matrix A d v) i i ≐ diagonalValue d v :=
  (entry_at _ _ _ _ _ hi hi).eqTrans (RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem trace (A d v : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] canonical v) :
    Γ ⊢[PRAAx] tr (matrix A d v) d ≐ v := by
  have e : Γ ⊢[PRAAx] tr (matrix A d v) d ≐ sum constantBody d (diagonalValue d v) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_matrix,subst_diagonalValue]
    rw [diagonal_at]
    exact diagonal _ _ _ _ hi
  refine e.eqTrans ((constant_sum _ _).eqTrans ((natScale_as_product _ _).eqTrans ?_))
  have t := TwistThetaFejerWeightedErrors.scaled_constant v d hd hv
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl _) (natScale_as_product _ _).eqSymm).eqTrans t)
  unfold diagonalValue
  ipra_gauss_eq

#print axioms diagonal
#print axioms separate
#print axioms trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
