import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingShell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReferenceDual

/-! A nonsingular trace pairing recovers the original system.
The only division is by the positive determinant of the
pairing. The coefficient targets in an integral box system
are canonical, so no residual recoding equality is required. -/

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

open GaussianScalarDeterminant (scalarDet)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (product_canonical)
open SpreadNeighborBox (system subst_system system_at target_input)
open SpreadNeighborMetricProgram (inverse_at)

theorem recover_component {T V : PTm 2} {W U f d X z i : PTm n}
    (a : Γ ⊢[PRAAx] system T V f d z)
    (u : Γ ⊢[PRAAx] identityCells (rightMap U W f f f) f)
    (h : Γ ⊢[PRAAx] columnEq (rightMap W (values T f d X z) f f one)
      (rightMap W (goals V f z) f f one) f) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] value T i d X z ≐ inst2 V i z := by
  have v := recode_congr (values_at T i f d X z hi (Γ := Γ))
  have g := recode_congr (goals_at V i f z hi (Γ := Γ))
  have c := (target_input (system_at a hi).andE₂).andE₂
  refine Prf.eqTrans ?_ (v.eqSymm.eqTrans ((recover_at u h hi).eqTrans
    (g.eqTrans (recode_eq _ c))))
  exact (recode_eq _ (product_canonical _ _ _ _ _ _ _ a.andE₁ a.andE₁)).eqSymm

theorem from_trace {W D F : PTm 1} {T V : PTm 2} {U X z : PTm n}
    (a : Γ ⊢[PRAAx] system T V (inst1 F z) (inst1 D z) z)
    (u : Γ ⊢[PRAAx] identityCells (rightMap U (inst1 W z) (inst1 F z) (inst1 F z) (inst1 F z)) (inst1 F z))
    (h : Γ ⊢[PRAAx] shell (formRows T W D F) (targetRows V W F) (inst1 F z) (inst1 D z) X z) :
    Γ ⊢[PRAAx] shell T V (inst1 F z) (inst1 D z) X z := by
  have r := target_column a.andE₁ h
  refine .andI h.andE₁ ?_
  ipra_enter [hi] with [a,u,r] using [subst_system,subst_identityCells,subst_rightMap,subst_columnEq,
    subst_values,subst_goals,subst_inst1,subst_value]
  exact recover_component a u r hi

theorem from_positive_det {W D F : PTm 1} {T V : PTm 2} {R X z : PTm n}
    (a : Γ ⊢[PRAAx] system T V (inst1 F z) (inst1 D z) z)
    (u : Γ ⊢[PRAAx] scalarDet (inst1 W z) (inst1 F z) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] shell (formRows T W D F) (targetRows V W F) (inst1 F z) (inst1 D z) X z) :
    Γ ⊢[PRAAx] shell T V (inst1 F z) (inst1 D z) X z :=
  from_trace a (inverse_at u hr) h

#print axioms from_positive_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
