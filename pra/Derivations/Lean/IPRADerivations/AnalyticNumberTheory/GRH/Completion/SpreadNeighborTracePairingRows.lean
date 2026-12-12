import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceValueColumns

/-! Reindex the coefficient tuple independently of the output row.
Each new equation is the linear combination with weights
in the corresponding row of the pairing matrix. -/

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

def family (T : PTm 2) : PTm 2 :=
  trace T (var 0) (sndT (sndT (var 1)))

def weights (W : PTm 1) : PTm 2 :=
  cell (inst1 W (sndT (var 1))) (fstT (var 1)) (var 0)

def rowMatrix (T : PTm 2) (W : PTm 1) (i d f z : PTm n) :=
  matrix (family T) (weights W) d f (pairT i z)

def formRows (T : PTm 2) (W D F : PTm 1) : PTm 2 :=
  let z := sndT (var 1)
  rowMatrix T W (var 0) (inst1 D z) (inst1 F z) z

def targetRows (V : PTm 2) (W F : PTm 1) : PTm 2 :=
  let z := var 1
  let f := inst1 F z
  cell (rightMap (inst1 W z) (goals V f z) f f one) (var 0) zero

ipra_subst rowMatrix [subst_matrix]

theorem family_at (T : PTm 2) (k i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (actual (family T)) k (pairT i z) ≐ trace T k z := by
  rw [actual_at]
  unfold trace
  ipra_eval [family,trace]

theorem weights_at (W : PTm 1) (k i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weights W) k (pairT i z) ≐ cell (inst1 W z) i k := by
  ipra_eval [weights,subst_inst1,subst_cell]

theorem form_rows_at (T : PTm 2) (W D F : PTm 1) (i z : PTm n) :
    Γ ⊢[PRAAx] trace (formRows T W D F) i z ≐ rowMatrix T W i (inst1 D z) (inst1 F z) z := by
  unfold trace
  ipra_eval [formRows,subst_rowMatrix,subst_inst1]

theorem target_rows_at (V : PTm 2) (W F : PTm 1) (i z : PTm n) :
    let f := inst1 F z
    inst2 (targetRows V W F) i z = cell (rightMap (inst1 W z) (goals V f z) f f one) i zero := by
  simp only [targetRows,inst2,subst_cell,subst_rightMap,subst_goals,subst_inst1,one,PTm.subst_succ,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms form_rows_at
#print axioms target_rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
