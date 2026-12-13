import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorFirstProduct

/-! The middle split entry detects the denominator of the outbound map.
This entry is available even for a packet of maximal rank. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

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

theorem transport_pull (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (rightMap U (clearMap (transport A X B N) c N) N N N) N := by
  have g := cancel_front u (rightMap_canonical X B N N N)
  exact copy_cells (rightMap_scale_right _ _ _ _ _ _) (clear_copy g (clear_pre x b))

theorem transport_return (v : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap X Y N N N) (matId N) N N)
    (a : Γ ⊢[PRAAx] canonicalCells A N N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (g : Γ ⊢[PRAAx] integerCells Y N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap V q N) N)
    (t : Γ ⊢[PRAAx] integerCells (clearMap (transport A X B N) c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap A (c*q) N) N := by
  have r := chain (assoc X B V N N N N) (chain (pre X N v)
    (rightMap_id_right _ _ _ (integer_canonical x)))
  have d := chain (assoc A (rightMap X B N N N) V N N N N) (pre A N r)
  have f := chain (post Y N d) (chain (assoc A X Y N N N N)
    (chain (pre A N y) (rightMap_id_right _ _ _ a)))
  exact clear_copy (flip f) (clear_post (clear_product t b) g)

#print axioms outbound_dvd
#print axioms transport_pull
#print axioms transport_return

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
