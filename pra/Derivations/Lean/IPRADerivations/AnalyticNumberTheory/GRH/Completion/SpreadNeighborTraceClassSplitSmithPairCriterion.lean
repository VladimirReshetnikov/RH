import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTwoPlaces

/-! A finite criterion for the maps preserving both trace forms.
At each end the Smith rank may be chosen independently. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc read subst_same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedKroneckerDeterminant (integerCells integerRow integerCells_at isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_natural isIntCell_qmul isIntCell_qone)
open SpreadCodedTowerHenselSeed (towerLatticeInv point_naturalPoint qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadOrthogonalProjector (adjoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}
open SpreadCodedPAdicIntegrality
open SpreadCodedAdaptedNeighbor (integerCells_of_matScale_pow_and_matIntegral)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell matIntegral_of_integerCells)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open SpreadCodedTraceFamily (omegaMat omegaMat_canonical codedRealify matZero matZero_canonical
  matZero_at codedTraceForm codedTraceForm_inj codedTraceForm_pull matScale_kron_right
  tower_lattice_eq_codedTraceForm tower_commute_of_two_forms codedRealify_of_commute_omegaMat
  okPull0 okPull1 okPull0_canonical okPull1_canonical unrealify0 unrealify1
  unrealify0_integer unrealify1_integer)
open SpreadNeighborSplitChart (residual)
open SpreadCodedTraceFamily (integerCells_codedRealify codedRealify_canonical codedRealify_inj)

variable {l : PTm n}

def maps (s e p k q l X : PTm n) :=
  let N := width s e
  integerCells X N ⋏
    same (pull (form s e p k) X N) (form s e q l) N N ⋏
    same (pull (partner s e p k) X N) (partner s e q l) N N

def admissible (s e p k q l A B : PTm n) :=
  let W := halfRank s e
  let N := width s e
  let X := restorePair s e p k q l A B
  integerCells A W ⋏ integerCells B W ⋏ similitude s e (p*q) A B ⋏
    matIntegral p X N N ⋏ matIntegral q X N N

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem maps_of_admissible (h : Γ ⊢[PRAAx] admissible s e p k q l A B) :
    Γ ⊢[PRAAx] maps s e p k q l (restorePair s e p k q l A B) := by
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  dsimp only [admissible] at h
  ipra_rcases h as ⟨x,y,r,u,v⟩
  have d := recover_denominator s e a hk b hl (integerCells_codedRealify x y)
  exact .andI (two_places hp hq (rightMap_canonical _ _ _ _ _) d u v)
    (restore_pair s e l a hk b x y r)

theorem admissible_of_maps (h : Γ ⊢[PRAAx] maps s e p k q l X) :
    let U := cleared s e p k q l X
    let W := halfRank s e
    let A := unrealify0 U W
    let B := unrealify1 U W
    Γ ⊢[PRAAx] admissible s e p k q l A B ⋏
      same (restorePair s e p k q l A B) X (width s e) (width s e) := by
  intro U W A B
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  dsimp only [maps] at h
  ipra_rcases h as ⟨x,f,g⟩
  have d := recovered_pair s e a hk b hl x f g
  have pair := neighbor_similitude s e a hk b hl x f g
  have t := copy_cells d x
  exact .andI (.andI pair.andE₁ (.andI pair.andE₂.andE₁ (.andI pair.andE₂.andE₂.andE₂
    (.andI (matIntegral_of_integerCells hp t) (matIntegral_of_integerCells hq t))))) d

theorem admissible_readback (h : Γ ⊢[PRAAx] admissible s e p k q l A B) :
    let X := restorePair s e p k q l A B
    let U := cleared s e p k q l X
    let W := halfRank s e
    Γ ⊢[PRAAx] same (unrealify0 U W) A W W ⋏ same (unrealify1 U W) B W W := by
  intro X U W
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  have m := maps_of_admissible s e hp hk hq hl h
  have pair := neighbor_similitude s e a hk b hl m.andE₁ m.andE₂.andE₁ m.andE₂.andE₂
  have r := cleared_recover s e a hk b hl (codedRealify_canonical A B W)
  exact codedRealify_inj (integer_canonical pair.andE₁) (integer_canonical pair.andE₂.andE₁)
    (integer_canonical h.andE₁) (integer_canonical h.andE₂.andE₁)
    (chain (flip pair.andE₂.andE₂.andE₁) r)

#print axioms maps_of_admissible
#print axioms admissible_of_maps
#print axioms admissible_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
