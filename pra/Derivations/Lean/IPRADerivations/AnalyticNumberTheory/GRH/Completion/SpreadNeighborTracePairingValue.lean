import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingRows

/-! Evaluate the transformed forms on an arbitrary integral or
rational vector. The result is obtained by ordinary matrix
multiplication on the value column, even before any target
equations are imposed. -/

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

theorem row_value (T : PTm 2) (W : PTm 1) (i d f X z : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cell (pull (rowMatrix T W i d f z) X d) zero zero ≐
      cell (rightMap (inst1 W z) (values T f d X z) f f one) i zero := by
  have e := compiled (Γ := Γ) (family T) (weights W) d f (pairT i z)
  refine (read (pulled _ _ _ X _ _ _ e) hd hd).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  unfold combination
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] using [subst_scalarData,subst_values,subst_inst1,subst_inputs,subst_pos]
  refine (pulled_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (scalar_body_at _ _ _ _ _).eqSymm)
  refine qmul_congr (weights_at _ _ _ _) (Prf.eqTrans ?_ (values_at _ _ _ _ _ _ hk).eqSymm)
  unfold value
  ipra_rw [family_at] using [subst_pull,subst_cell]

theorem projected (T : PTm 2) (W D F : PTm 1) (i X z : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 D z)) (hi : Γ ⊢[PRAAx] lt i (inst1 F z)) :
    let f := inst1 F z
    Γ ⊢[PRAAx] value (formRows T W D F) i (inst1 D z) X z ≐
      cell (rightMap (inst1 W z) (values T f (inst1 D z) X z) f f one) i zero := by
  unfold value
  ipra_rw [form_rows_at] using [subst_pull,subst_cell]
  exact row_value _ _ _ _ _ _ _ hd hi

#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
