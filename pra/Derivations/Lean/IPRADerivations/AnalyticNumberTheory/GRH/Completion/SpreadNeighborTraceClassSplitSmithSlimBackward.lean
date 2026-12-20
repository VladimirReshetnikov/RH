import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPacket

/-! Integral columns descend through the source isometry when both
its inverse and the inverse source chart are integral. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap transport cancel_front)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (natural_point_one subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same chain flip pre post assoc subst_same)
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


theorem backwards (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (g : Γ ⊢[PRAAx] integerCells U N)
    (f : Γ ⊢[PRAAx] integerCells Y N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] column (rightMap (clearMap (transport A X B N) one N) V N N N) N j) :
    Γ ⊢[PRAAx] column (rightMap B V N N N) N j := by
  let M := transport A X B N
  have ca : Γ ⊢[PRAAx] canonicalCells M N N := rightMap_canonical _ _ _ _ _
  have t : Γ ⊢[PRAAx] same (clearMap M one N) M N N :=
    chain (matScale_congr natural_point_one (same_refl _ _ _)) (matScale_one _ _ _ ca)
  have e := chain (pre U N t) (cancel_front u (rightMap_canonical X B N N N))
  have r := chain (pre Y N e) (cancel_front y b)
  have d := chain (assoc Y U (clearMap M one N) N N N N) r
  have v := chain (flip (assoc (rightMap Y U N N N) (clearMap M one N) V N N N N)) (post V N d)
  exact column_copy (flip v) (column_product (integerCells_rightMap f g) h hj) hj

#print axioms backwards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
