import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialColumns

/-! Take the first packet from A and the dual packet from B.
Select inverse rows in the same order as the forward columns. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalFiberVandermonde (table table_lookup subst_table)

def packet (A B u k j : PTm n) := select (side u k j) A B
def index (u k i : PTm n) := u*side u k i+digit u k i

def frontBody : PTm 3 :=
  let u := fstT (sndT (var 2))
  let k := sndT (sndT (var 2))
  cell (packet (fstT (fstT (var 2))) (sndT (fstT (var 2))) u k (var 1))
    (var 0) (index u k (var 1))

/- `SpreadNeighborSplitChart.front` is also declared by `SpreadNeighborTraceClassSplitAdjoin`, and
the umbrella imports both modules. This table and its substitution lemma therefore live in `Partial`
and are exported: modules that import this one keep writing `front` and `subst_front`. -/
namespace Partial

def front (A B u k : PTm n) := table frontBody (two*u) (two*u) (pairT (pairT A B) (pairT u k))

end Partial

export Partial (front)

def returnBody : PTm 3 :=
  let u := fstT (sndT (var 2))
  let k := sndT (sndT (var 2))
  cell (packet (fstT (fstT (var 2))) (sndT (fstT (var 2))) u k (var 0))
    (index u k (var 0)) (var 1)

def rear (A B u k : PTm n) := table returnBody (two*u) (two*u) (pairT (pairT A B) (pairT u k))

ipra_subst packet [subst_side]
ipra_subst index [subst_side,subst_digit]
namespace Partial

ipra_subst front [subst_table]

end Partial

export Partial (subst_front)

ipra_subst rear [subst_table]

theorem front_col (A B k : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*u)) :
    Γ ⊢[PRAAx] matchesCol (front A B u k) (packet A B u k j) j (index u k j) (two*u) := by
  unfold matchesCol
  ipra_enter [hi] with [hj] using [subst_front,subst_packet,subst_index]
  refine (table_lookup frontBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,frontBody,subst_cell,subst_packet,subst_index]

theorem rear_row (A B k : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*u)) :
    Γ ⊢[PRAAx] matchesRow (rear A B u k) (packet A B u k i) i (index u k i) (two*u) := by
  unfold matchesRow
  ipra_enter [hj] with [hi] using [subst_rear,subst_packet,subst_index]
  refine (table_lookup returnBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,returnBody,subst_cell,subst_packet,subst_index]

theorem index_lt (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i (two*u)) :
    Γ ⊢[PRAAx] lt (index u k i) (two*u) :=
  flat_lt (unpack hk hi).andE₁ (unpack hk hi).andE₂.andE₁

#print axioms front_col
#print axioms rear_row
#print axioms index_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
