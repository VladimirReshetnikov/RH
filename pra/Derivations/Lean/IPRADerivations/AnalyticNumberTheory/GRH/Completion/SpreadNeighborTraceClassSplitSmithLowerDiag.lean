import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSmallDiag

/-! Read the second diagonal of the scaled inverse in a first-block
column estimate. Its coefficient is just 64, independent of rank. -/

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
open SpreadCodedShellBounds (tower_lattice_isometry_bound int_box_of_positive_sub)
open SpreadCodedTowerBoxes (iterInv_diag_at)
open GaussianPositiveRealArithmetic (positive_congr)
open SpreadCodedKroneckerDeterminant (kron_read adjBlock)
open SpreadNeighborSplitWeak (tower_width)
open SpreadCodedCyclotomicGramInverse
  (towerAlpha towerBeta iterWidth iterInv)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard tower_totient)
open GaussianScalarColumnSelection (cell_congr)

private theorem adj11 : Γ ⊢[PRAAx] cell (adjBlock : PTm n) one one ≐ naturalPoint two := by
  unfold adjBlock
  have z : Γ ⊢[PRAAx] lt one two := by ipra_le!
  refine (GaussianRationalFiberVandermonde.table_lookup _ two two zero one one z z).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_eqb,
    GaussianRationalMetric.subst_qnegative, subst_naturalPoint,
    PTm.subst_num, Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
    two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl one))).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one))

theorem lower_diag (s e : PTm n) (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) :
    let k := halfRank s e + i
    Γ ⊢[PRAAx] cell (towerLatticeInv s e) k k ≐ naturalPoint (num 64) := by
  intro k
  let E := exponents towerAlpha towerBeta
  let x := pairT s e
  let W := iterWidth bases E (num 5) x
  have w : Γ ⊢[PRAAx] W ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  have h := lt_congr (.eqRefl i) w.eqSymm hi
  have z : Γ ⊢[PRAAx] lt one two := by ipra_le!
  have t := kron_read adjBlock (iterInv bases E (num 5) x) two two W W one i one i z h z h
  have d := iterInv_diag_at (E := E) (bases_guard (num 5) x) h
  have a : Γ ⊢[PRAAx] k ≐ W * one + i := congrAdd (w.eqSymm.eqTrans (by ipra_ring : Γ ⊢[PRAAx] W ≐ W * one)) (.eqRefl _)
  have r : Γ ⊢[PRAAx] naturalPoint (two * pw two (num 5 : PTm n)) ≐ naturalPoint (num 64) := by
    have e : Γ ⊢[PRAAx] two * pw two (num 5 : PTm n) ≐ num 64 := by
      ipra_rw [pw_succ two (num 4),pw_succ two (num 3),pw_succ two two,pw_succ two one,
        pw_succ two zero,pw_zero two] using [pw,subst_ap2]
      ipra_ring
    ipra_rw [e] using [subst_naturalPoint]
  exact (cell_congr (.eqRefl (towerLatticeInv s e)) a a).eqTrans
    (t.eqTrans ((qmul_congr adj11 d).eqTrans ((natural_point_mul _ _).eqTrans r)))

theorem second_lt (s e : PTm n) (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) :
    Γ ⊢[PRAAx] lt (halfRank s e + i) (width s e) := by
  change Γ ⊢[PRAAx] lt (halfRank s e + i) (two * halfRank s e)
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (halfRank s e) hi)

theorem lower_square (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let a := magnitude (clearMap X c (width s e)) (halfRank s e + i) j
    Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 64*(c*c*(two*halfRank s e))) := by
  intro a
  let G := towerLattice s e
  let U := clearMap X c (width s e)
  let H := matScale (naturalPoint (c*c)) G (width s e) (width s e)
  have h := chain (scale_pull G X (width s e) c) (matScale_congr (.eqRefl _) iso)
  have j' := first_lt s e hj
  have i' := second_lt s e hi
  have b := tower_lattice_isometry_bound s e U H _ _ (integer_canonical int) h i' j'
  have u := lower_diag s e hi
  have v := upper_diag s e hj
  have r := (matScale_at (naturalPoint (c*c)) G _ _ _ _ j' j').eqTrans
    ((qmul_congr (.eqRefl (naturalPoint (c*c))) v).eqTrans (natural_point_mul _ _))
  have t := (qmul_congr u r).eqTrans (natural_point_mul _ _)
  exact int_box_of_positive_sub (integerCells_at int i' j')
    (positive_congr (qsub_congr t (.eqRefl _)) b)

#print axioms lower_diag
#print axioms second_lt
#print axioms lower_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
