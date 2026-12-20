import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorFirstProduct

/-! The middle split entry detects the denominator of the outbound map.
This entry is available even for a packet of maximal rank. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap clear_copy clear_pre cancel_front)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (flip subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit splitDiagVal_mid subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open SpreadCodedLatticeGeometry (diagSplit_at splitDiagEntry_eq)

theorem outbound_dvd (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (pos : Γ ⊢[PRAAx] lt zero k)
    (h : Γ ⊢[PRAAx] integerCells (clearMap (outbound s e p k) c (width s e)) (width s e)) :
    Γ ⊢[PRAAx] dvd p c := by
  let N := width s e
  have g := integral_frame s e p hk
  have d := SpreadCodedLatticeGeometry.diagSplit_canonical (natural_canonical (Γ := Γ) p)
    (GaussianRationalHorner.ofGaussian_canonical oneCode p hp)
    (GaussianRationalSyntheticDivision.qone_canonical) k N
  have m := cancel_front g.andE₂.andE₂.andE₂ d
  have b := clear_copy (flip m) (clear_pre g.andE₂.andE₁ h)
  have v : Γ ⊢[PRAAx] lt k N := by
    change Γ ⊢[PRAAx] lt k (two * halfRank s e)
    ipra_le! with [pos,hk]
  have t : Γ ⊢[PRAAx] lt k (k+k) := by ipra_le! with [pos]
  have r : Γ ⊢[PRAAx] cell (outward p k N) k k ≐ ofGaussian oneCode p :=
    (diagSplit_at _ _ _ _ _ _ _ v v).eqTrans
      ((splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _)).eqTrans (splitDiagVal_mid _ _ _ _ _ (le_refl _) t))
  exact scalar_dvd hp (isIntCell_congr ((matScale_at _ _ _ _ _ _ v v).eqTrans
    (qmul_congr (.eqRefl _) r)) (integerCells_at b v v))

#print axioms outbound_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
