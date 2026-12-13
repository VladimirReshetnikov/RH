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




theorem clear_copy (h : Γ ⊢[PRAAx] same A B N N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap A c N) N :=
  copy_cells (matScale_congr (.eqRefl _) h) b

theorem clear_post (a : Γ ⊢[PRAAx] integerCells (clearMap A c N) N)
    (b : Γ ⊢[PRAAx] integerCells B N) :
    Γ ⊢[PRAAx] integerCells (clearMap (rightMap A B N N N) c N) N :=
  copy_cells (flip (rightMap_scale_left _ _ _ _ _ _)) (integerCells_rightMap a b)

theorem clear_pre (a : Γ ⊢[PRAAx] integerCells A N)
    (b : Γ ⊢[PRAAx] integerCells (clearMap B c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap (rightMap A B N N N) c N) N :=
  copy_cells (flip (rightMap_scale_right _ _ _ _ _ _)) (integerCells_rightMap a b)

theorem transport_finish (a : Γ ⊢[PRAAx] integerCells (clearMap A c N) N)
    (x : Γ ⊢[PRAAx] integerCells X N)
    (v : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N) :
    Γ ⊢[PRAAx] integerCells (rightMap (clearMap (transport A X B N) c N) V N N N) N := by
  have t := chain (assoc X B V N N N N) (chain (pre X N v)
    (rightMap_id_right _ _ _ (integer_canonical x)))
  have g := chain (assoc A (rightMap X B N N N) V N N N N) (pre A N t)
  exact copy_cells (rightMap_scale_left _ _ _ _ _ _) (clear_copy g (clear_post a x))

theorem cancel_front (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (x : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] same (rightMap U (rightMap A X N N N) N N N) X N N :=
  chain (flip (assoc _ _ _ _ _ _ _)) (chain (post X N u) (rightMap_id_left _ _ _ x))

theorem transport_start (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (g : Γ ⊢[PRAAx] integerCells Y N)
    (a : Γ ⊢[PRAAx] integerCells (clearMap U p N) N)
    (t : Γ ⊢[PRAAx] integerCells (clearMap (transport A X B N) c N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap B (p*c) N) N := by
  have d := pre Y N (cancel_front u (rightMap_canonical X B N N N))
  have f := chain d (cancel_front y b)
  exact clear_copy (flip f) (clear_pre g (clear_product a t))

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

#print axioms clear_copy
#print axioms clear_post
#print axioms clear_pre
#print axioms transport_finish
#print axioms cancel_front
#print axioms transport_start
#print axioms inbound_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
