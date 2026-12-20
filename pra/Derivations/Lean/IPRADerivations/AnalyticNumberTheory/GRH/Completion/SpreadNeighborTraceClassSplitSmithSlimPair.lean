import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimBoth

/-! A basis-aligned CM transport has an integral first column at j
when its second column and the jth imaginary direction are integral. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (transport)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same chain post subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open SourceCoefficientReductionSignedScalar (subst_signed)
open RationalSupMetric (subst_numeratorOf)
open Ternary (subst_numOf)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalFiberVandermonde (subst_delta)

open SpreadCodedTraceFamily (codedRealify omegaBlock integerCells_omegaBlock)

open SpreadCodedTraceFamily (rightMap_kron kron_same_of_same)

theorem aligned (L : PTm n) (f : Γ ⊢[PRAAx] canonicalCells F two two)
    (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u)) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap X (kron F L two two u u) N N N)
      (matAdd (kron F (rightMap A L u u u) two two u u)
        (kron (rightMap omegaBlock F two two two) (rightMap B L u u u) two two u u) N N) N N := by
  have t := chain (rightMap_kron (Γ := Γ) (matId two) A F L two u)
    (kron_same_of_same (rightMap_id_left _ _ _ f) (same_refl _ _ _))
  exact chain (post _ _ h) (chain (rightMap_add_left _ _ _ _ _ _)
    (matAdd_congr t (rightMap_kron _ _ _ _ _ _)))

theorem aligned_column (x w : PTm n) (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u))
    (hj : Γ ⊢[PRAAx] lt j u)
    (b : Γ ⊢[PRAAx] column (rightMap B L u u u) u j)
    (v : Γ ⊢[PRAAx] column (rightMap X (kron (frame x w) L two two u u) (two*u) (two*u) (two*u))
      (two*u) (u*one+j)) :
    Γ ⊢[PRAAx] column (rightMap X (kron (frame x w) L two two u u) (two*u) (two*u) (two*u))
      (two*u) j := by
  have f : Γ ⊢[PRAAx] integerCells (frame x w) two := four_integer _ _ _ _
  have y := integerCells_rightMap integerCells_omegaBlock f
  have z := aligned L (integer_canonical f) h
  have a := real_column y (rightMap_canonical _ _ _ _ _) z b v hj
  exact first_column f y z a b hj

#print axioms aligned
#print axioms aligned_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
