import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProductColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProductRows

/-! Pulling back a linear combination of equations by X
gives the same combination of their pullbacks. Both sides
use actual finite products in the Gaussian rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadNeighborTraceForm (pull subst_pull)

theorem move (left : Bool) (T W : PTm 2) (O X d f z : PTm n)
    (e : Γ ⊢[PRAAx] observes T W O d f z) :
    Γ ⊢[PRAAx] observes (moved left T) (lifted W) (act left O X d) d f (grid X d z) := by
  ipra_enter [hi,hj] with [e] using [subst_cell,subst_combination,subst_grid,subst_act,subst_observes]
  exact (rows left _ _ _ _ _ _ _ _ _ e hi hj).eqSymm.eqTrans
    ((GaussianRationalFubini.fubini _ _ _ _).eqTrans (columns left _ _ _ _ _ _ _ _ hi hj))

def inputs (X d z : PTm n) := grid (adjoint X d d) d (grid X d z)
ipra_subst inputs [subst_grid,subst_adjoint]

theorem pulled (T W : PTm 2) (O X d f z : PTm n) (e : Γ ⊢[PRAAx] observes T W O d f z) :
    Γ ⊢[PRAAx] observes (moved true (moved false T)) (lifted (lifted W))
      (pull O X d) d f (inputs X d z) :=
  move true _ _ _ (adjoint X d d) _ _ _ (move false _ _ _ X _ _ _ e)

theorem pulled_at (T W : PTm 2) (X d z i j ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (body (moved true (moved false T)) (lifted (lifted W))) ℓ
      (pos i j (inputs X d z)) ≐ qmul (inst2 W ℓ z) (cell (pull (inst2 T ℓ z) X d) i j) := by
  have g := (moved_at (Γ := Γ) true (moved false T) ℓ (adjoint X d d) d (grid X d z)).eqTrans
    (congr_act _ (moved_at false T ℓ X d z) (.eqRefl _) (.eqRefl _))
  refine (body_at _ _ _ _ _ _).eqTrans (qmul_congr
    ((lifted_at _ _ _ _ _).eqTrans (lifted_at _ _ _ _ _)) ?_)
  change Γ ⊢[PRAAx] cell (inst2 (moved true (moved false T)) ℓ
    (grid (adjoint X d d) d (grid X d z))) i j ≐ _
  ipra_rw [g] using [subst_cell]

#print axioms pulled

#print axioms pulled_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
