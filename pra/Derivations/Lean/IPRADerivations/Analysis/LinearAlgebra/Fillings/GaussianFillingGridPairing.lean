import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGrid
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMultinomialPairing

/-! # The reproducing kernel on the grouped power grid

The two weighted pairings are powers of inner products of the
original labels. Moving a grouped map across that inner product
supplies the adjoint identity for the entire grid. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianKroneckerPowers (monomial_power_vector)
open GaussianMultinomial (readsMonomials pairing)
open GaussianMultinomialWeights (kernel subst_kernel)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalReciprocal (powerF)
open GaussianReproducingKernel (cross subst_cross)
open SpreadMatrixTrace (same row)
open TerminalNullFrame.MonomialValue (subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E M b m i T t : PTm n}

theorem grid_reads (A : PTm n) (width : Γ ⊢[PRAAx] le (pw b (coordinateCount E M)) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] readsMonomials (grid E A M b m) i (gridImage E A M b i) b (coordinateCount E M) := by
  unfold readsMonomials
  ipra_enter [he] with [width,hi] using
    [subst_cell,subst_grid,subst_gridImage,subst_coordinateCount,subst_monomial]
  exact grid_at _ _ _ _ (lt_of_lt_of_le he width) hi

theorem power_reads (width : Γ ⊢[PRAAx] le (pw b (coordinateCount E M)) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] readsMonomials (GaussianVandermondeSolve.matrix m) i
      (gridPoint E M b i) b (coordinateCount E M) := by
  unfold readsMonomials
  ipra_enter [he] with [width,hi] using [subst_cell,GaussianVandermondeSolve.subst_matrix,
    subst_gridPoint,subst_coordinateCount,subst_monomial]
  exact (GaussianVandermondeSolve.matrix_at (lt_of_lt_of_le he width) hi).eqTrans
    (monomial_power_vector _ he).eqSymm

theorem grid_pairing (A : PTm n) (room : Γ ⊢[PRAAx] le t T)
    (width : Γ ⊢[PRAAx] le (pw (succ T) (coordinateCount E M)) m) :
    let W := GaussianVandermondeSolve.matrix m
    let K := kernel T (coordinateCount E M) t m
    Γ ⊢[PRAAx] same (cross K W (grid E A M (succ T) m) m m)
      (cross K (grid E (adjoints E A M) M (succ T) m) W m m) m m := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [room,width] using
    [subst_cell,subst_cross,subst_kernel,subst_coordinateCount,GaussianVandermondeSolve.subst_matrix,
      subst_grid,subst_adjoints]
  refine (pairing room width hi hj (power_reads width hi) (grid_reads _ width hj)).eqTrans
    (Prf.eqTrans ?_ (pairing room width hi hj (grid_reads _ width hi) (power_reads width hj)).eqSymm)
  exact congrAp2 powerF (.eqRefl _) (updateLabels_adjoint _ _ _ _ _)

#print axioms grid_reads
#print axioms power_reads
#print axioms grid_pairing

end LeanProofs.IPRA.Analysis.GaussianFillingAction
