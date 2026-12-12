import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingColumn

/-! Every solution of the coefficient equations gives a solution
of all trace equations. Conversely, the trace shell gives equality
of the two projected columns without a bijectivity assumption. -/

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

theorem source_column {T V : PTm 2} {f d X z : PTm n} (h : Γ ⊢[PRAAx] shell T V f d X z) :
    Γ ⊢[PRAAx] columnEq (values T f d X z) (goals V f z) f := by
  ipra_enter [hi] with [h] using [subst_shell,subst_values,subst_goals,subst_cell]
  exact (values_at _ _ _ _ _ _ hi).eqTrans ((component h hi).eqTrans (goals_at _ _ _ _ hi).eqSymm)

theorem to_trace (W : PTm 1) {T V : PTm 2} {D F : PTm 1} {X z : PTm n}
    (hd : Γ ⊢[PRAAx] lt zero (inst1 D z))
    (h : Γ ⊢[PRAAx] shell T V (inst1 F z) (inst1 D z) X z) :
    Γ ⊢[PRAAx] shell (formRows T W D F) (targetRows V W F) (inst1 F z) (inst1 D z) X z := by
  refine .andI h.andE₁ ?_
  ipra_enter [hi] with [hd,h] using [subst_shell,subst_value,subst_inst1]
  rw [target_rows_at]
  exact (projected T W D F _ _ _ hd hi).eqTrans (multiply_at _ (source_column h) hi)

theorem target_column {W D F : PTm 1} {T V : PTm 2} {X z : PTm n}
    (hd : Γ ⊢[PRAAx] lt zero (inst1 D z))
    (h : Γ ⊢[PRAAx] shell (formRows T W D F) (targetRows V W F) (inst1 F z) (inst1 D z) X z) :
    let f := inst1 F z
    Γ ⊢[PRAAx] columnEq (rightMap (inst1 W z) (values T f (inst1 D z) X z) f f one)
      (rightMap (inst1 W z) (goals V f z) f f one) f := by
  dsimp only
  ipra_enter [hi] with [hd,h] using [subst_shell,subst_values,subst_goals,subst_cell,subst_rightMap,subst_inst1]
  have r := component h hi
  rw [target_rows_at] at r
  exact (projected T W D F _ _ _ hd hi).eqSymm.eqTrans r

#print axioms to_trace
#print axioms target_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
