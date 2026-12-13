import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorChart

/-! On an integral chart the imaginary coefficient controls all
denominators. Subtract its integral tensor summand, then read off
the real coefficient from the second packet. -/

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


open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer)

theorem remove_add (a : Γ ⊢[PRAAx] canonical A) (b : Γ ⊢[PRAAx] isIntCell B)
    (c : Γ ⊢[PRAAx] isIntCell (qadd A B)) : Γ ⊢[PRAAx] isIntCell A := by
  refine isIntCell_congr ?_ (isIntCell_qadd c (isIntCell_qnegative b))
  change Γ ⊢[PRAAx] qsub (qadd A B) B ≐ A
  ipra_gauss_eq with [a]

theorem real_ready (b : Γ ⊢[PRAAx] integerCells B N) (c : Γ ⊢[PRAAx] integerCells J N)
    (h : Γ ⊢[PRAAx] same X (matAdd A B N N) N N) (y : Γ ⊢[PRAAx] ready X J N k) :
    Γ ⊢[PRAAx] ready A J N k := by
  have g := chain (post J N h) (rightMap_add_left _ _ _ _ _ _)
  have f := integerCells_rightMap b c
  unfold ready readyRow readyAt
  ipra_enter [hi,hj,d] with [y,g,f] using [subst_ready,subst_same,subst_integerCells,subst_matAdd,
    subst_rightMap,subst_cell,subst_isIntCell]
  have v := (read g hi hj).eqTrans (matAdd_at _ _ _ _ _ _ hi hj)
  exact remove_add (canonical_at (rightMap_canonical _ _ _ _ _) hi hj) (integerCells_at f hi hj)
    (isIntCell_congr v (ready_at y hi hj d))

theorem integral_of_imag (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] canonicalCells A (halfRank s e) (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] same X (codedRealify A B (halfRank s e)) (width s e) (width s e))
    (d : Γ ⊢[PRAAx] integerCells (rightMap X (outbound s e p k) (width s e) (width s e) (width s e))
      (width s e)) : Γ ⊢[PRAAx] integerCells X (width s e) := by
  let u := halfRank s e
  let N := width s e
  have t := assoc (Γ := Γ) X (towerChart s e p k) (outward p k N) N N N N
  have r := ready_of_scaled hp (copy_cells t d)
  have i := integerCells_of_isKron (kron_isKron omegaBlock B two two u u) integerCells_omegaBlock b
  have y := real_ready i (integral_frame s e p hk).andE₁ h r
  exact copy_cells h (integerCells_codedRealify (integral_real s e p hk a y) b)

#print axioms remove_add
#print axioms real_ready
#print axioms integral_of_imag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
