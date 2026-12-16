import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameListValue

/-! # Compute the label before attaching it to the list parameter -/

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

/-- Reserve the first component for the label. Compute the chart, lift,
two codes and width from the second component alone. -/
def withLabel (P : ListProgram) : ListProgram :=
  let y := sndT (var 0)
  ⟨chartAt P.chart y, P.form, P.indexed, repAt P.representative y,
    inst1 P.formCode y, inst1 P.actionCode y, inst1 P.width y,
    inst2 P.base (var 0) (sndT (var 1))⟩

theorem value_withLabel (P : ListProgram) (C : FrameLattices) (i x : PTm q) :
    inst2 (P.withLabel.value C) i x = inst2 (P.value C) i (sndT x) := by
  rw [value_at,value_at]
  have tail (a : PTm 1) : inst1 (inst1 a (sndT (var 0))) x = inst1 a (sndT x) := by
    rw [inst1,subst_inst1,subst_sndT,Syn.subst_var]
    rfl
  have read (a : PTm 2) : inst2 (inst2 a (var 0) (Syn.shift (sndT (var 0)))) i x =
      inst2 a i (sndT x) := by
    rw [inst2,subst_inst2,input_shift,Syn.subst_var]
    simp only [inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  simp only [withLabel,chartAt,repAt,tail,read]

theorem label_at (P : ListProgram) (C : FrameLattices) (i m x : PTm q) :
    Γ ⊢[PRAAx] inst2 (P.withLabel.value C) i (pairT m x) ≐ inst2 (P.value C) i x := by
  rw [value_withLabel]
  ipra_congr (inst2 (P.value C) (var 0) (var 1) : PTm 2)
    with [.eqRefl i,snd_pair m x] using [subst_inst2]

theorem keep_at_label (ok : Γ ⊢[PRAAx] P.withLabel.typed C i (pairT m x))
    (e : Γ ⊢[PRAAx] inst2 (P.value C) i x ≐ m) :
    Γ ⊢[PRAAx] neg (inst2 (P.withLabel.keep C) i (pairT m x) ≐ zero) :=
  (P.withLabel.keep_iff C i _).iffMpr (.andI ok
    ((P.label_at C i m x).eqTrans (e.eqTrans (fst_pair m x).eqSymm)))

#print axioms value_withLabel
#print axioms keep_at_label

end ListProgram

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
