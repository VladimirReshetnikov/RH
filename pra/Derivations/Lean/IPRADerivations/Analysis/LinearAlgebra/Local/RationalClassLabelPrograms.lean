import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation

/-! # Reading the induced map of a kernel on the image

Decode the label to a class, shift its address by the kernel,
then return the label of the resulting class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses

def encoder (b : ClassImage) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  index b.key (up b.rows) (var 1)
    (classSeed (up b.E) (up b.e) (up b.d) (up b.D) (up b.width) (var 0))

def decoder (b : ClassImage) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  indexClass (up b.E) (up b.e) (up b.d) (up b.D) (up b.width)
    (rep b.key (up b.rows) (var 1) (var 0))

def move (b : ClassImage) (T m : PTm 1) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  inst2 b.encoder (kernelAddress (up b.E) (up b.e) (up b.d) (up b.D)
    (up T) (up m) b.decoder) (var 1)

theorem encoder_at (b : ClassImage) (a : PTm 1) :
    inst2 b.encoder a (var 0) = b.label a := by
  simp only [encoder,label,seed,inst2,subst_index,subst_classSeed,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem decoder_at (b : ClassImage) (j : PTm 1) :
    inst2 b.decoder j (var 0) = b.decode j := by
  simp only [decoder,decode,address,inst2,subst_indexClass,subst_rep,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem move_at (b : ClassImage) (T m j : PTm 1) :
    inst2 (b.move T m) j (var 0) =
      b.label (kernelAddress b.E b.e b.d b.D T m (b.decode j)) := by
  change Syn.subst ![j,var 0] (b.move T m) = _
  simp only [move,subst_inst2,subst_kernelAddress,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var,encoder_at]
  rw [← decoder_at]
  rfl

#print axioms encoder_at
#print axioms decoder_at
#print axioms move_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
