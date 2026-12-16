import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameListProgram

/-! # Evaluate a term label independently of the retention bit -/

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
variable {T : Chart q} {U : Representative (q+1)}

open RationalIntegralBlocks (integerRect)
open RationalDeterminantPrimeIntegral (integerMatrix)

namespace ListProgram

variable {P : ListProgram}

def value (P : ListProgram) (C : FrameLattices) : PTm 2 :=
  let z := Syn.shift P.chart.address
  labelAt (Syn.shift P.formCode) (Syn.shift P.actionCode) (Syn.shift P.chart.columns)
    P.representative.matrix (inst1 C.motion.level z) (C.frameSize (Syn.shift P.width) z)
    (Syn.shift P.width) (inst1 C.complement.degree z)

def typed (P : ListProgram) (C : FrameLattices) (i x : PTm q) :=
  let z := inst1 P.chart.address x
  let d := C.frameSize (inst1 P.width x) z
  let M := inst1 C.motion.level z
  let h := inst1 C.complement.degree z
  let G := inst2 (C.candidateForm P.chart P.representative zero P.width) i x
  let J := inst2 (C.candidateAction P.chart P.representative (var 0) P.width) i x
  neg (inst2 P.base i x ≐ zero) ⋏ integerMatrix G d ⋏ integerRect J d (d*h) ⋏
    rectKey G d d M ≐ inst1 P.formCode x ⋏ rectKey J d (d*h) M ≐ inst1 P.actionCode x

theorem input_shift (a : PTm 1) (i x : PTm q) :
    Syn.subst ![i,x] (Syn.shift a) = inst1 a x := by
  unfold Syn.shift inst1
  rw [Syn.subst_subst]
  congr 1

theorem value_at (P : ListProgram) (C : FrameLattices) (i x : PTm q) :
    let z := inst1 P.chart.address x
    let w := inst1 P.width x
    inst2 (P.value C) i x =
      labelAt (inst1 P.formCode x) (inst1 P.actionCode x) (inst1 P.chart.columns x)
        (inst2 P.representative.matrix i x) (inst1 C.motion.level z) (C.frameSize w z)
        w (inst1 C.complement.degree z) := by
  simp only [inst2,value,subst_labelAt,frameSize,subst_inst1,input_shift,PTm.subst_add,PTm.subst_mul]

theorem keep_iff (P : ListProgram) (C : FrameLattices) (i x : PTm q) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (P.keep C) i x ≐ zero))
      (P.typed C i x ⋏ inst2 (P.value C) i x ≐ fstT x) := by
  have h := C.selectMarks_iff (Γ := Γ) P.base P.formCode P.actionCode (fstT (var 0))
    P.chart P.representative zero P.width i x
  have e : inst1 (fstT (var 0)) x = fstT x := by
    simp only [inst1,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  simp only [candidateMark,formula_hasMarkB,subst_hasMark,frameSize,subst_inst1,input_shift,
    PTm.subst_add,PTm.subst_mul,e] at h
  rw [value_at]
  refine .iffI ?_ ?_
  · ipra_enter [a] with [h]
    have ok := h.iffMp a
    unfold hasMark at ok
    ipra_rcases ok as ⟨base,ig,ij,kg,kj,l⟩
    exact .andI (.andI base (.andI ig (.andI ij (.andI kg kj)))) l
  · ipra_enter [a] with [h]
    apply h.iffMpr
    ipra_rcases a as ⟨t,l⟩
    unfold typed at t
    ipra_rcases t as ⟨base,ig,ij,kg,kj⟩
    exact .andI base (.andI ig (.andI ij (.andI kg (.andI kj l))))

#print axioms keep_iff

end ListProgram

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
