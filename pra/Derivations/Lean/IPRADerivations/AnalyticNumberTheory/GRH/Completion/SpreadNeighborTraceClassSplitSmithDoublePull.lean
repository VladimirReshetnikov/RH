import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDouble

/-! Pulling back the tower by a doubled map just pulls back the
residual form in the second tensor factor. -/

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
open SpreadCodedShellBounds (integerCells_congr_dim)
open SpreadCodedKroneckerDeterminant (kron)
open SpreadNeighborSplitChart (residual)
open SpreadNeighborOrdinaryBlock (block)
open SpreadCodedCyclotomicGramInverse (towerAlpha towerBeta iter_spec)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadCodedTowerHenselSeed (self_adjoint_block)
open SpreadNeighborSplitWeak (tower_width)

theorem residual_integer (s e : PTm n) :
    Γ ⊢[PRAAx] integerCells (residual s e) (halfRank s e) :=
  integerCells_congr_dim
    (Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e))
    (iter_spec bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
      (bases_guard _ _)).andE₂.andE₂.andE₁

theorem doubled_pull (s e A : PTm n) :
    let W := halfRank s e
    let N := width s e
    Γ ⊢[PRAAx] same (pull (towerLattice s e) (doubled A W) N)
      (codedTraceForm (pull (residual s e) A W) (matZero W W) W) N N := by
  intro W N
  let C := residual s e
  let K := kron block C two two W W
  let U := doubled A W
  let I := matId (two : PTm n)
  let V := kron (adjoint I two two) (adjoint A W W) two two W W
  have hc := integer_canonical (residual_integer (Γ := Γ) s e)
  have g := chain (tower_lattice_eq_codedTraceForm (Γ := Γ) s e)
    (codedTraceForm_zero_part C W hc)
  have b := canonical_of_same (flip (self_adjoint_block (Γ := Γ))) (adjoint_canonical block two two)
  have l : Γ ⊢[PRAAx] same (pull block I two) block two two :=
    chain (post (rightMap block I two two two) two (adjoint_id two))
      (chain (rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _))
        (rightMap_id_right _ _ _ b))
  refine chain (pull_congr g (same_refl U N N)) ?_
  refine chain (post (rightMap K U N N N) N (adjoint_kron I A two W)) ?_
  refine chain (pre V N (rightMap_kron block C I A two W)) ?_
  exact chain (rightMap_kron _ _ _ _ _ _)
    (chain (kron_same_of_same l (same_refl (pull C A W) W W))
      (flip (codedTraceForm_zero_part _ _ (rightMap_canonical _ _ _ _ _))))

theorem residual_isometry (s e : PTm n) (int : Γ ⊢[PRAAx] integerCells X (width s e))
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (basePartner s e) X (width s e)) (basePartner s e)
      (width s e) (width s e)) :
    let W := halfRank s e
    let A := unrealify0 X W
    Γ ⊢[PRAAx] integerCells A W ⋏ same (pull (residual s e) A W) (residual s e) W W := by
  intro W A
  have x := doubled_tower s e int iso u
  have a := chain (flip (doubled_pull (Γ := Γ) s e A))
    (chain (pull_congr (same_refl _ _ _) (flip x)) (chain iso (tower_lattice_eq_codedTraceForm s e)))
  have c := integer_canonical (residual_integer (Γ := Γ) s e)
  exact .andI (unrealify0_integer int)
    (codedTraceForm_inj (rightMap_canonical _ _ _ _ _) (matZero_canonical W W)
      c (matZero_canonical W W) a).andE₁

#print axioms residual_integer
#print axioms doubled_pull
#print axioms residual_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
