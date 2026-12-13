import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorMeet

/-! Compare two transports with a common source. Equality of the
rational matrices forces an integral change of target chart. -/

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




theorem integral_change
    (a : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] same (rightMap D V N N N) (matId N) N N)
    (g : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] integerCells Y N) (z : Γ ⊢[PRAAx] integerCells J N)
    (h : Γ ⊢[PRAAx] same (transport A X B N) (transport A J D N) N N) :
    Γ ⊢[PRAAx] integerCells (rightMap B V N N N) N := by
  have f := chain (flip (cancel_front a (rightMap_canonical X B N N N)))
    (chain (pre U N h) (cancel_front a (rightMap_canonical J D N N N)))
  have r := chain (assoc J D V N N N N) (chain (pre J N b)
    (rightMap_id_right _ _ _ (integer_canonical z)))
  have t := chain (flip (assoc X B V N N N N)) (chain (post V N f) r)
  have d := chain (flip (cancel_front g (rightMap_canonical B V N N N))) (pre Y N t)
  exact copy_cells d (integerCells_rightMap y z)

theorem common_target (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hi : Γ ⊢[PRAAx] le i (halfRank s e))
    (x : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (z : Γ ⊢[PRAAx] maps s e p k q i J)
    (h : Γ ⊢[PRAAx] same (between s e p k q l X) (between s e p k q i J) (width s e) (width s e)) :
    Γ ⊢[PRAAx] integerCells (rightMap (inbound s e q l) (outbound s e q i)
      (width s e) (width s e) (width s e)) (width s e) :=
  integral_change (inverse_transition s e (prime_pos hp) hk).andE₂
    (inverse_transition s e (prime_pos hq) hi).andE₂ x.andE₂.andE₂.andE₂ x.andE₂.andE₁.andE₁ z.andE₁ h

theorem unscale_both (hc : Γ ⊢[PRAAx] le one c) (a : Γ ⊢[PRAAx] canonicalCells A N N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (h : Γ ⊢[PRAAx] same (clearMap A c N) (clearMap B c N) N N) :
    Γ ⊢[PRAAx] same A B N N :=
  chain (flip (divide_clear hc a)) (chain (matScale_congr (.eqRefl _) h) (divide_clear hc b))

#print axioms integral_change
#print axioms common_target
#print axioms unscale_both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
