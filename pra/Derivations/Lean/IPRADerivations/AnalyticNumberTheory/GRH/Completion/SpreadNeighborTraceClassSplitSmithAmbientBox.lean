import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithScalePull

/-! The conductor cancels from the box even for a rational isometry
presented with an arbitrary positive clearing denominator. -/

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
open SpreadNeighborOrdinaryConductor (tower_totient)

theorem conductor_cancel (s e a : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 147840*(c*c*(num 4620*halfRank s e)))) :
    Γ ⊢[PRAAx] lt a (num 124*c) := by
  let q := modulus s e
  have cnt : Γ ⊢[PRAAx] halfRank s e ≐ num 3840*(num 3*pw (num 3) e*pw two s) := tower_totient _ _
  have pos : Γ ⊢[PRAAx] le one (q*(c*c)) := by ipra_pos with [hc] using [q,modulus]
  have gap : Γ ⊢[PRAAx] lt (num 141926400) (num 142058864) :=
    Foundations.NumeralPrimes.num_lt (by norm_num)
  have strict : Γ ⊢[PRAAx] lt (num 147840*(c*c*(num 4620*halfRank s e)))
      (num 9239*q*(num 124*c*(num 124*c))) := by
    ipra_rw [cnt]
    refine lt_congr ?_ ?_ (Order.mul_lt_mul_right pos gap) <;> unfold q modulus <;> ipra_ring
  refine .orE (lt_or_le a (num 124*c)) Prf.hyp0 ?_
  exact le_lt_absurd _ (mul_le_mul_left _ (Common.mul_le_mul Prf.hyp0 Prf.hyp0))
    (lt_of_le_of_lt h strict).wk

theorem ambient_box (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (width s e)) :
    Γ ⊢[PRAAx] lt (magnitude (clearMap X c (width s e)) i j) (num 124*c) :=
  conductor_cancel s e _ hc (scaled_square s e iso int hi hj)

#print axioms conductor_cancel
#print axioms ambient_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
