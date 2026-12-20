import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAmbientBox

/-! The first block of columns sees the smaller diagonal of the trace form.
This lowers the bound on the cleared entries from 124c to 3c. -/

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
open SpreadCodedCyclotomicGramInverse (towerLattice)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X c j i : PTm n}
open SpreadCodedTowerBoxes (tower_lattice_inv_diag_bound iterForm_diag_at)
open SpreadCodedKroneckerDeterminant (kron_read)
open SpreadNeighborOrdinaryBlock (block block00)
open SpreadCodedCyclotomicGramInverse
  (towerAlpha towerBeta iterWidth iterForm)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard tower_totient)
open GaussianScalarColumnSelection (cell_congr)

theorem upper_diag (s e : PTm n) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] cell (towerLattice s e) j j ≐ naturalPoint (two * halfRank s e) := by
  let E := exponents towerAlpha towerBeta
  let x := pairT s e
  let W := iterWidth bases E (num 5) x
  have w : Γ ⊢[PRAAx] W ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  have h := lt_congr (.eqRefl j) w.eqSymm hj
  have z : Γ ⊢[PRAAx] lt zero two := by ipra_le!
  have t := kron_read block (iterForm bases E (num 5) x) two two W W zero j zero j z h z h
  have d := iterForm_diag_at (E := E) (bases_guard (num 5) x) h
  have a : Γ ⊢[PRAAx] j ≐ W * zero + j := by ipra_ring
  have r : Γ ⊢[PRAAx] naturalPoint W ≐ naturalPoint (halfRank s e) := by
    ipra_rw [w] using [subst_naturalPoint]
  exact (cell_congr (.eqRefl (towerLattice s e)) a a).eqTrans
    (t.eqTrans ((qmul_congr block00 (d.eqTrans r)).eqTrans (natural_point_mul _ _)))

theorem first_lt (s e : PTm n) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] lt j (width s e) :=
  lt_of_lt_of_le hj (le_congr (.eqRefl _) (by ipra_ring :
    Γ ⊢[PRAAx] halfRank s e + halfRank s e ≐ two * halfRank s e) (le_add_right _ _))

theorem small_square (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let a := magnitude (clearMap X c (width s e)) i j
    Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 147840*(c*c*(two*halfRank s e))) := by
  have u := tower_lattice_inv_diag_bound s e i hi
  exact le_trans (scaled_square_of_diagonal s e iso int hi (first_lt s e hj)
    u.andE₁ (upper_diag s e hj)) (Common.mul_le_mul u.andE₂.andE₂ (le_refl _))

theorem small_cancel (s e a : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] le (num 9239*modulus s e*(a*a))
      (num 147840*(c*c*(two*halfRank s e)))) :
    Γ ⊢[PRAAx] lt a (num 3*c) := by
  let q := modulus s e
  have cnt : Γ ⊢[PRAAx] halfRank s e ≐ num 3840*(num 3*pw (num 3) e*pw two s) := tower_totient _ _
  have pos : Γ ⊢[PRAAx] le one (q*(c*c)) := by ipra_pos with [hc] using [q,modulus]
  have gap : Γ ⊢[PRAAx] lt (num 61440) (num 83151) :=
    Foundations.NumeralPrimes.num_lt (by norm_num)
  have strict : Γ ⊢[PRAAx] lt (num 147840*(c*c*(two*halfRank s e)))
      (num 9239*q*(num 3*c*(num 3*c))) := by
    ipra_rw [cnt]
    refine lt_congr ?_ ?_ (Order.mul_lt_mul_right pos gap) <;> unfold q modulus <;> ipra_ring
  refine .orE (lt_or_le a (num 3*c)) Prf.hyp0 ?_
  exact le_lt_absurd _ (mul_le_mul_left _ (Common.mul_le_mul Prf.hyp0 Prf.hyp0))
    (lt_of_le_of_lt h strict).wk

theorem small_box (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells (clearMap X c (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] lt (magnitude (clearMap X c (width s e)) i j) (num 3*c) :=
  small_cancel s e _ hc (small_square s e iso int hi hj)

#print axioms upper_diag
#print axioms first_lt
#print axioms small_square
#print axioms small_cancel
#print axioms small_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
