import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassGeometric

/-! A global integral basis can fail to have the leading regular
block. Give zero credit to such classes. Their automorphism
weights remain in the denominator of the mass comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadMassOrbit (mass)
open SpreadNeighborShellSampling (credit credit_at)

def selected (A : Program) (Z : Family) (B : Structure) (radius : PTm 1) (keep : PTm 2) :=
  sel (eqb keep zero) (count A Z B radius) zero

def supports (A : Program) (Z : Family) (B : Structure) (keep : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.compact.counts (Syn.shift y)) ⟶
    inst2 keep (var 0) (Syn.shift y) ≐ zero ⟶ aligned A Z B (var 0) (Syn.shift y))

theorem selected_count (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (keep : PTm 2) (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (t y : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] (inst2 keep t y ≐ zero ⟶ aligned A Z B t y)) :
    Γ ⊢[PRAAx] le (inst2 (selected A Z B radius keep) t y) (inst2 (A.storedCount radius) t y) := by
  have u : inst2 (selected A Z B radius keep) t y =
      sel (eqb (inst2 keep t y) zero) (inst2 (count A Z B radius) t y) zero := by
    simp [inst2,selected,sel]
  rw [u]
  ipra_rcases eq_or_ne (inst2 keep t y) zero as e | e with [hd,h]
  · exact le_congr (sel_one (eqb_of_eq e)).eqSymm (.eqRefl _)
      (stored_count A Z B radius hf hv hs _ _ hd (h.impE e))
  · exact le_congr (sel_zero (eqb_of_ne e)).eqSymm (.eqRefl _) (zero_le _)

theorem selected_credit (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (keep : PTm 2) (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (y : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] supports A Z B keep y) :
    let W := A.compact.weights
    let N := inst1 A.compact.counts y
    Γ ⊢[PRAAx] le (mass (credit W (selected A Z B radius keep)) N y)
      (mass (credit W (A.storedCount radius)) N y) := by
  dsimp only [mass]
  apply sum_le_params
  ipra_enter [ht] with [hd] using [subst_inst1]
  rw [credit_at,credit_at]
  exact mul_le_mul_left _ (selected_count A Z B radius keep hf hv hs _ _ hd (h.allOpen.wk.impE ht))

#print axioms selected_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
