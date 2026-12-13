import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRigidity

/-! Integral automorphisms of the two tower forms are block diagonal
with identical diagonal blocks. -/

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
open SpreadCodedTraceFamily
open SpreadCodedShellBounds (kron_canonical)
open SpreadCodedKroneckerDeterminant (kron)
open SpreadNeighborSplitChart (residual)
open SpreadNeighborOrdinaryBlock (block)
open SpreadCodedCyclotomicGramInverse (towerAlpha towerBeta)
open SpreadNeighborOrdinaryConductor (bases exponents)
open SpreadCodedTowerHenselSeed (generalLattice subst_generalLattice)
open SpreadNeighborTraceForm (subst_pull)
open SpreadMatrixTrace (row)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

theorem lower_block (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells X (width s e)) :
    let W := halfRank s e
    Γ ⊢[PRAAx] same (unrealify1 X W) (matZero W W) W W := by
  dsimp only
  unfold same row
  change Γ ⊢[PRAAx] same (pull (generalLattice bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e)) X (width s e)) (generalLattice bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e)) (width s e) (width s e) at iso
  ipra_enter [hi,hj] with [iso,int] using [subst_same,subst_integerCells,subst_unrealify1,
    subst_matZero,subst_pull,subst_generalLattice,subst_pairT,width,halfRank,modulus,
    phi,pw,subst_ap2]
  exact (unrealify1_at _ _ _ _ hi hj).eqTrans
    ((tower_lower_zero (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift e)) iso int hi hj).eqTrans
      (matZero_at _ _ _ _ hi hj).eqSymm)

def doubled (A W : PTm n) := kron (matId two) A two two W W

theorem doubled_real (A N : PTm n) :
    Γ ⊢[PRAAx] same (codedRealify A (matZero N N) N) (doubled A N) (two*N) (two*N) :=
  chain (matAdd_congr (same_refl _ (two*N) (two*N)) (kron_matZero_right omegaBlock two N))
    (matAdd_zero_right (kron_canonical (matId two) A two two N N))

theorem doubled_tower (s e : PTm n) (int : Γ ⊢[PRAAx] integerCells X (width s e))
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (basePartner s e) X (width s e)) (basePartner s e)
      (width s e) (width s e)) :
    let W := halfRank s e
    Γ ⊢[PRAAx] same X (doubled (unrealify0 X W) W) (width s e) (width s e) := by
  intro W
  have a := tower_commute_of_two_forms s e (towerLattice s e) X (omegaMat W)
    (integer_canonical int) (omegaMat_canonical _) iso u
  have b := codedRealify_of_commute_omegaMat (integer_canonical int) a
  exact chain b (chain (codedRealify_congr (same_refl _ _ _) (lower_block s e iso int))
    (doubled_real _ _))

#print axioms lower_block
#print axioms doubled_real
#print axioms doubled_tower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
