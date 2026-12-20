import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSmallDiag

/-! Read the second diagonal of the scaled inverse in a first-block
column estimate. Its coefficient is just 64, independent of rank. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianIntegerCells (integerCells)
open SpreadMatrixTrace (same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width modulus tower_width)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTowerHenselSeed (towerLatticeInv)
open SpreadCodedCyclotomicGramInverse (towerLattice)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X c j i : PTm n}
open SpreadCodedTowerBoxes (iterInv_diag_at)
open SpreadCodedKroneckerDeterminant (kron_read adjBlock adjBlock11)
open SpreadCodedCyclotomicGramInverse
  (towerAlpha towerBeta iterWidth iterInv)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open GaussianScalarColumnSelection (cell_congr)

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
    (t.eqTrans ((qmul_congr adjBlock11 d).eqTrans ((natural_point_mul _ _).eqTrans r)))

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
      (num 64*(c*c*(two*halfRank s e))) :=
  scaled_square_of_diagonal s e iso int (second_lt s e hi) (first_lt s e hj)
    (lower_diag s e hi) (upper_diag s e hj)

#print axioms lower_diag
#print axioms second_lt
#print axioms lower_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
