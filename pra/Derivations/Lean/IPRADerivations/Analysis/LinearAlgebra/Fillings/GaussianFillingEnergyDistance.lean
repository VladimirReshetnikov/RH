import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergy
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingVariation
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Entrywise distance from Jacobi Gram matrices to their diagonals

Only off-diagonal entries contribute. The squared tolerance there is
twice 1/Q², so the distance is at most 2/Q. This estimate holds for
each column independently of the number of retained fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances)
open GaussianJacobi (representative subst_representative representative_gram)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (squaredTolerance squared_tolerance_represents distanceBounded subst_distanceBounded)
open GaussianScalarListedDiagonal (diagonal subst_diagonal)
open MetricTactics (distance_zero_of_bounded distance_refl)
open RationalArgmin (rationalLE transitive)
open RationalConvexSecants (add_natural_representation compare_same_from_natural)
open SpreadOrthogonalProjector (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d Q r N i j : PTm n}

private theorem double_tolerance (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] rationalLE (RationalJacobi.twice (squaredTolerance one Q)) (squaredTolerance two Q) := by
  have w := Common.one_le_mul _ _ hq hq
  have h := squared_tolerance_represents one Q hq
  exact compare_same_from_natural _ _ _ _ _ w (add_natural_representation _ _ _ _ _ w h h)
    (squared_tolerance_represents two Q hq) (le_of_eq_add (d := two) (by ipra_alg))

theorem representative_gram_distance (T m : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] le r N)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    let U := representative T m r Q
    Γ ⊢[PRAAx] distanceBounded (cell (gram U m r) i j)
      (cell (diagonal (energyList U m r N) r) i j) two Q := by
  dsimp only
  ipra_cases eq_or_ne i j as [e,ne] with [hq,hr,hi,hj]
  · ipra_rw [e.eqSymm,energy_diagonal_at (representative T m r Q) m hr hi]
      using [subst_distanceBounded,subst_cell]
    exact distance_refl hq
  · refine distance_congr (.eqRefl _) (energy_off_diagonal _ _ _ hi hj ne).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_zero_of_bounded hq ?_)
    exact transitive (representative_gram T m hq hi hj ne) (double_tolerance hq)

theorem representative_entry_distances (T m : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] le r N) :
    let U := representative T m r Q
    Γ ⊢[PRAAx] entryDistances (gram U m r) (diagonal (energyList U m r N) r) r two Q := by
  dsimp only
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hq,hr] using [subst_gram,subst_diagonal,subst_representative,
    subst_energyList,subst_cell,subst_distanceBounded]
  exact representative_gram_distance _ _ hq hr hi hj

theorem representatives_close (A : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hn : Γ ⊢[PRAAx] dimensions D d N) :
    let U := representatives D A d Q
    Γ ⊢[PRAAx] entriesClose D (grams D U d) (diagonals D (energyLists D U d N) d) d two Q := by
  dsimp only
  unfold entriesClose
  ipra_enter [hk] with [hq,hn] using [subst_dimensions,subst_grams,subst_diagonals,
    subst_representatives,subst_energyLists]
  ipra_scope k sh Δ shifting [D,A,d,N,Q]
  let U := representatives D' A' d' Q'
  let L := energyLists D' U d' N'
  ipra_rw [grams_at D' U hk,diagonals_at D' L hk,energyLists_at D' U N' hk,representatives_at D' A' Q' hk]
    using [subst_entryDistances,subst_diagonal,subst_energyList,subst_gram]
  exact representative_entry_distances _ _ hq (dimension_le hn hk)

#print axioms representative_gram_distance
#print axioms representative_entry_distances
#print axioms representatives_close

end LeanProofs.IPRA.Analysis.GaussianFillingAction
