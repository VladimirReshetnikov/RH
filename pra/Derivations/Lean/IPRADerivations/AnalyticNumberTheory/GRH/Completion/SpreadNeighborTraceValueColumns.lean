import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceObservationMatrix

/-! Package the original values and targets as columns.
Their first column is used to multiply all coefficient
equations by a single trace pairing matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell component)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborTraceForm (pull subst_pull)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def valueBody (T : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  value T (fstT (var 1)) (fstT (fstT u)) (sndT (fstT u)) (sndT u)

def goalBody (V : PTm 2) : PTm 2 :=
  inst2 V (fstT (var 1)) (sndT (var 1))

def values (T : PTm 2) (f d X z : PTm n) := table (valueBody T) f (grid d X z)
def goals (V : PTm 2) (f z : PTm n) := table (goalBody V) f z

ipra_subst values [subst_table,subst_grid]
ipra_subst goals [subst_table]

theorem value_body_at (T : PTm 2) (i j d X z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody T) j (pairT i (grid d X z)) ≐ value T i d X z := by
  ipra_eval [valueBody,grid,subst_value]

theorem values_at (T : PTm 2) (i f d X z : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cell (values T f d X z) i zero ≐ value T i d X z :=
  (at_cell (valueBody T) _ hi (le_trans (Common.one_le_succ i) hi)).eqTrans
    (value_body_at _ _ _ _ _ _)

theorem goal_body_at (V : PTm 2) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (goalBody V) j (pairT i z) ≐ inst2 V i z := by
  ipra_eval [goalBody]
  exact congrInst2 V (fst_pair _ _) (snd_pair _ _)

theorem goals_at (V : PTm 2) (i f z : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cell (goals V f z) i zero ≐ inst2 V i z :=
  (at_cell (goalBody V) _ hi (le_trans (Common.one_le_succ i) hi)).eqTrans
    (goal_body_at _ _ _ _)

#print axioms values_at
#print axioms goals_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
