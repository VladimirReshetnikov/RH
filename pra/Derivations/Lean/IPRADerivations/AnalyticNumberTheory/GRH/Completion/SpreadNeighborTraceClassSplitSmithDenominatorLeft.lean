import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorFirstProduct

/-! Integral imaginary entries and integral pullback to the source
force integrality of the whole CM map. -/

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

ipra_subst inward [subst_diagSplit,GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_oneCode,
  subst_naturalPoint,GaussianRationalSyntheticDivision.subst_qone]

theorem first_integral (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le k u)
    (a : Γ ⊢[PRAAx] integerCells (unchart (SpreadNeighborSplitChart.back x w) H K u k) (two*u))
    (b : Γ ⊢[PRAAx] integerCells B (two*u))
    (f : Γ ⊢[PRAAx] same X (matAdd (doubled D u) B (two*u) (two*u)) (two*u) (two*u))
    (h : Γ ⊢[PRAAx] integerCells (rightMap (inward p k (two*u)) (rightMap
      (unchart (SpreadNeighborSplitChart.back x w) H K u k) X (two*u) (two*u) (two*u))
      (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] integerCells (rightMap H D u u u) u := by
  have r := integer_canonical (Γ := Γ) (SpreadNeighborSplitChart.back_integer x w)
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hp,hk,a,b,f,h,r] using [subst_isIntCell,subst_cell,subst_rightMap,subst_inward,
    subst_unchart,SpreadNeighborSplitChart.subst_back,subst_matAdd,subst_same,subst_doubled,subst_integerCells,
    subst_canonicalCells]
  exact primitive_back _ _ (canonical_at (rightMap_canonical _ _ _ _ _) hi hj)
    (isIntCell_congr (first_product _ _ _ _ r hk lo hi hj)
      (left_real_at hp hk hi (flat_lt lo hj) a b f h))
    (isIntCell_congr (first_product _ _ _ _ r hk SpreadNeighborSplitChart.hi hi hj)
      (left_real_at hp hk hi (flat_lt SpreadNeighborSplitChart.hi hj) a b f h))

theorem remove_left (l : Γ ⊢[PRAAx] integerCells L u)
    (a : Γ ⊢[PRAAx] integerCells H u)
    (h : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (d : Γ ⊢[PRAAx] canonicalCells D u u)
    (f : Γ ⊢[PRAAx] integerCells (rightMap H D u u u) u) :
    Γ ⊢[PRAAx] integerCells D u :=
  copy_cells (flip (cancel_front (reverse_integer a h) d)) (integerCells_rightMap l f)

theorem inbound_integral (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] canonicalCells A (halfRank s e) (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] same X (codedRealify A B (halfRank s e)) (width s e) (width s e))
    (d : Γ ⊢[PRAAx] integerCells (rightMap (inbound s e p k) X (width s e) (width s e) (width s e))
      (width s e)) : Γ ⊢[PRAAx] integerCells X (width s e) := by
  let u := halfRank s e
  let N := width s e
  have v := valid_tower (Γ := Γ) s e
  unfold valid compatible at v
  ipra_rcases v as ⟨l,_,c,_,m,_,_⟩
  have t := assoc (Γ := Γ) (inward p k N) (towerBack s e p k) X N N N N
  have i := integerCells_of_isKron (kron_isKron omegaBlock B two two u u) integerCells_omegaBlock b
  have g := first_integral hp hk (integral_frame s e p hk).andE₂.andE₁ i h (copy_cells (flip t) d)
  exact copy_cells h (integerCells_codedRealify (remove_left l c m a g) b)

#print axioms first_integral
#print axioms remove_left
#print axioms inbound_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
