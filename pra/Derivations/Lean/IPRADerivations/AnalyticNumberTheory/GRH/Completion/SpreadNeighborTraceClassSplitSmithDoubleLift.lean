import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDoublePull

/-! Conversely any integral isometry of the residual lattice lifts to
an integral isometry of both tower forms. The top-left block recovers
the isometry, making the two constructions mutually inverse. -/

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
open SpreadCodedKroneckerDeterminant (subst_kron)
open SpreadNeighborSplitChart (residual)
open SpreadNeighborOrdinaryBlock (block)
open SpreadMatrixTrace (row)

theorem doubled_readback (a : Γ ⊢[PRAAx] integerCells A N) :
    Γ ⊢[PRAAx] same (unrealify0 (doubled A N) N) A N N := by
  have d := doubled_real (Γ := Γ) A N
  unfold same row
  ipra_enter [hi,hj] with [a,d] using [subst_same,subst_unrealify0,subst_integerCells,
    subst_codedRealify,subst_matZero,doubled,subst_kron,subst_matId]
  have u {i w : PTm (n+2)} {Δ : List (Fm PTm (n+2))} (h : Δ ⊢[PRAAx] lt i w) :
      Δ ⊢[PRAAx] lt i (two*w) :=
    lt_of_lt_of_le h (le_congr (.eqRefl w) (by ipra_ring) (le_add_right w w))
  exact (unrealify0_at _ _ _ _ hi hj).eqTrans
    ((read d (u hi) (u hj)).eqSymm.eqTrans (codedRealify_block00 (integer_canonical a) hi hj))

theorem doubled_commutes (a : Γ ⊢[PRAAx] integerCells A N) :
    let U := doubled A N
    let Ω := omegaMat N
    let m := two*N
    Γ ⊢[PRAAx] same (rightMap U Ω m m m) (rightMap Ω U m m m) m m := by
  intro U Ω m
  have d := doubled_real (Γ := Γ) A N
  exact chain (post Ω m (flip d)) (chain
    (codedRealify_commute_omegaMat (integer_canonical a) (matZero_canonical _ _)) (pre Ω m d))

theorem doubled_lift (s e : PTm n) (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (iso : Γ ⊢[PRAAx] same (pull (residual s e) A (halfRank s e)) (residual s e)
      (halfRank s e) (halfRank s e)) :
    let U := doubled A (halfRank s e)
    let N := width s e
    Γ ⊢[PRAAx] integerCells U N ⋏
      same (pull (towerLattice s e) U N) (towerLattice s e) N N ⋏
      same (pull (basePartner s e) U N) (basePartner s e) N N := by
  intro U N
  let W := halfRank s e
  let C := residual s e
  let G := towerLattice s e
  let Ω := omegaMat W
  let V := adjoint U N N
  have t := copy_cells (flip (doubled_real A W)) (integerCells_codedRealify a (integerCells_matZero W))
  have p := chain (codedTraceForm_zero_part _ _ (rightMap_canonical _ _ _ _ _))
    (chain (kron_same_of_same (same_refl block two two) iso)
      (flip (codedTraceForm_zero_part C W (integer_canonical (residual_integer s e)))))
  have g := chain (doubled_pull (Γ := Γ) s e A) (chain p (flip (tower_lattice_eq_codedTraceForm s e)))
  have f := chain (assoc G Ω U N N N N)
    (chain (pre G N (flip (doubled_commutes a))) (flip (assoc G U Ω N N N N)))
  exact .andI t (.andI g (chain (pre V N f)
    (chain (flip (assoc V (rightMap G U N N N) Ω N N N N)) (post Ω N g))))

#print axioms doubled_readback
#print axioms doubled_commutes
#print axioms doubled_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
