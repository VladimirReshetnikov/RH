import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorScalar

/-! Cancel the target inverse in a transported map. In the reverse
direction a clearing scalar for the transported map gives a clearing
scalar for the target inverse chart. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap clear_copy clear_post)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (chain flip pre assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

theorem inbound_dvd (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (pos : Γ ⊢[PRAAx] lt zero l)
    (h : Γ ⊢[PRAAx] integerCells (clearMap (inbound s e q l) c (width s e)) (width s e)) :
    Γ ⊢[PRAAx] dvd q c := by
  let N := width s e
  have g := integral_frame s e q hl
  have d := SpreadCodedLatticeGeometry.diagSplit_canonical
    (GaussianRationalHorner.ofGaussian_canonical oneCode q hq) (natural_canonical (Γ := Γ) q)
    (GaussianRationalSyntheticDivision.qone_canonical) l N
  have t := chain (assoc (inward q l N) (towerBack s e q l) (towerChart s e q l) N N N N)
    (chain (pre _ _ g.andE₂.andE₂.andE₂) (rightMap_id_right _ _ _ d))
  exact diagonal_dvd hq pos (first_lt s e (lt_of_lt_of_le pos hl))
    (clear_copy (flip t) (clear_post h g.andE₁))

#print axioms inbound_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
