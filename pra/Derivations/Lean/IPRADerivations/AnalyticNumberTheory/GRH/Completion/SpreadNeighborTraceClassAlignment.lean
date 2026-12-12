import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassScale

/-! The remaining class data consist of the ordinary matrices
at the actual compact representatives and the unit column
of the reference pairing. There is no determinant condition
for the one-sided transfer. -/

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

open SpreadNeighborTraceFamily.Family (subst_diagonal)
open SpreadNeighborRankWeights.Program (subst_reprAt)
open SpreadNeighborSquareShell (component)
open SpreadMatrixTrace (pre post)

def system (A : Program) (B : Structure) :=
  traces B (functional B (degree A)) (size A) (degree A)

def row (A : Program) (Z : Family) (B : Structure) (j t y : PTm n) :=
  let z := pairT t y
  let d := inst1 A.base.size y
  same (inst2 Z.ordinary j (pairT (A.reprAt t y) y)) (trace (system A B) j z) d d ⋏
    cell (traceMatrix B (degree A) z) j zero ≐ Z.diagonal j (sndT y)

def aligned (A : Program) (Z : Family) (B : Structure) (t y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.params.forms (Syn.shift y)) ⟶
    row A Z B (var 0) (Syn.shift t) (Syn.shift y))

ipra_subst row [subst_same,subst_trace,subst_traceMatrix,subst_cell,subst_diagonal,subst_inst1,subst_reprAt]
ipra_subst aligned [subst_row,Syn.shift_subst,Syn.subst_shift,subst_inst1]

theorem row_at {A : Program} {Z : Family} {B : Structure} {j t y : PTm n}
    (h : Γ ⊢[PRAAx] aligned A Z B t y) (hj : Γ ⊢[PRAAx] lt j (inst1 A.params.forms y)) :
    Γ ⊢[PRAAx] row A Z B j t y := by
  ipra_elim h at j with [hj] using [subst_row,subst_inst1]

theorem ordinary_value (A : Program) (Z : Family) (B : Structure) (j t y X : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (r : Γ ⊢[PRAAx] row A Z B j t y) :
    let z := pairT t y
    let d := inst1 A.base.size y
    Γ ⊢[PRAAx] value (A.ordinaryForms Z) j d X z ≐ value (system A B) j d X z := by
  dsimp only
  have g := r.andE₁
  ipra_rw [(A.ordinary_forms_at Z j t y (Γ := Γ)).eqSymm] at g using [subst_same]
  exact SpreadMatrixTrace.read (pre _ _ (post _ _ g)) hd hd

theorem transfer (A : Program) (Z : Family) (B : Structure) (t y X : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] aligned A Z B t y)
    (v : Γ ⊢[PRAAx] shell (system A B) (traceTargets B (degree A) (prime Z))
      (inst1 A.params.forms y) (inst1 A.base.size y) X (pairT t y)) :
    Γ ⊢[PRAAx] shell (A.ordinaryForms Z) Z.normTargets
      (inst1 A.params.forms y) (inst1 A.base.size y) X (pairT t y) := by
  refine .andI v.andE₁ ?_
  ipra_enter [hj] with [hd,v,h] using [subst_inst1,subst_shell,subst_aligned,subst_value]
  have r := row_at h hj
  exact (ordinary_value A Z B _ _ _ _ hd r).eqTrans
    ((component v hj).eqTrans (norm _ _ _ _ _ _ hj r.andE₂))

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
