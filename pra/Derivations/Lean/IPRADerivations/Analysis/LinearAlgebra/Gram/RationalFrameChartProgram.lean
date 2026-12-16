import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkProgram

/-! # Specialize list programs at an arbitrary parameter under the row binder -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn
open FrameChoice (Representative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i x b n j f g u m : PTm q}
variable {T : Chart 1} {U : Representative 2}
variable {A B V M w : PTm 1}

def chartAt (T : Chart 1) (x : PTm q) : Chart q :=
  let e := fun a => inst1 a x
  let R := T.coords
  ⟨⟨e R.rank, e R.embedding, e R.projection, e R.coefficients, e R.twist⟩,
    e T.conjugation, e T.address, T.forms, e T.columns, e T.pad, e T.padImage,
    e T.padWidth, e T.frameCoeff, e T.padCoeff, e T.selector, e T.top, e T.mark, e T.width⟩

def repAt (U : Representative 2) (x : PTm q) : Representative (q+1) :=
  ⟨inst2 U.index (var 0) (Syn.shift x), inst2 U.matrix (var 0) (Syn.shift x)⟩

theorem row_subst_shift (a : PTm 1) (x : PTm q) :
    Syn.subst ![var 0,Syn.shift x] (Syn.shift a) = Syn.shift (inst1 a x) := by
  unfold Syn.shift inst1
  rw [Syn.subst_subst,Syn.subst_subst]
  congr 1
  funext i
  fin_cases i
  rfl

def indexForm (V : PTm 1) : PTm 2 := inst1 V (var 0)

theorem indexForm_at (V : PTm 1) (a y : PTm q) :
    inst2 (indexForm V) a y = inst1 V a := by
  simp only [inst2,indexForm,subst_inst1,Syn.subst_var,Matrix.cons_val_zero]

/-- When the class index determines the form, the number and packing of
the other variables in the ambient context are immaterial. -/
theorem candidateForm_at (C : FrameLattices) (U : Representative 2) (w : PTm 1)
    (x N : PTm q) (h : T.forms = indexForm V) :
    Syn.subst ![var 0,Syn.shift x] (C.candidateForm T U zero w) =
      C.candidateForm (chartAt T x) (repAt U x) N (inst1 w x) := by
  simp only [candidateForm,chartAt,repAt,h,indexForm_at,subst_metric,subst_inst1,PTm.subst_mul,
    row_subst_shift]
  rfl

#print axioms candidateForm_at

open OrbitMap (coordinateAction subst_frameScalars subst_restrictAction)
open RationalPositiveDefiniteInverse (subst_ratInv)

private theorem coordinate_at (C : FrameLattices) (T : Chart 1) (w : PTm 1) (x : PTm q) :
    inst1 (coordinateAction T.coords (inst1 C.complement.fieldData T.address)
      T.conjugation w (inst1 C.motion.dimension T.address) (inst1 C.complement.degree T.address)) x =
      coordinateAction (chartAt T x).coords (inst1 C.complement.fieldData (chartAt T x).address)
        (chartAt T x).conjugation (inst1 w x) (inst1 C.motion.dimension (chartAt T x).address)
        (inst1 C.complement.degree (chartAt T x).address) := by
  rw [inst1]
  simp only [chartAt,coordinateAction,Coordinates.action,subst_frameScalars,
    subst_restrictAction,subst_evaluator,PTm.subst_mul,subst_inst1]
  rfl

theorem candidateAction_at (C : FrameLattices) (T : Chart 1) (U : Representative 2)
    (w : PTm 1) (x : PTm q) :
    Syn.subst ![var 0,Syn.shift x] (C.candidateAction T U (var 0) w) =
      C.candidateAction (chartAt T x) (repAt U x) x (inst1 w x) := by
  have e : inst1 (var 0) x = x := rfl
  simp only [candidateAction,transportedAction,subst_restrictAction,subst_ratInv,
    frameSize,subst_inst1,subst_pairT,PTm.subst_mul,PTm.subst_add,row_subst_shift,
    Syn.subst_var,Matrix.cons_val_zero,e,coordinate_at]
  rfl

#print axioms candidateAction_at

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
