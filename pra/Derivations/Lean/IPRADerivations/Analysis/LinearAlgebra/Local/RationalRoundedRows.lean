import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedRestriction

/-! # A family of rounded rows sharing a basis and a grid -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegerRounding

open_ipra

/-- Leave the row index free and pass the common parameter through
to the basis, dimension, scale and grid spacing. -/
def roundedRows (R : PTm 2) (B d Q c : PTm 1) : PTm 2 :=
  roundedRow R (inst1 B (var 1)) (inst1 d (var 1)) (inst1 Q (var 1)) (inst1 c (var 1))

@[simp] theorem roundedRows_at (R : PTm 2) (B d Q c j : PTm 1) :
    inst2 (roundedRows R B d Q c) j (var 0) =
      roundedRow (inst2 R j (var 0)) B d Q c := by
  simp only [inst2,roundedRows,subst_roundedRow,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

#print axioms roundedRows_at

end LeanProofs.IPRA.Analysis.RationalIntegerRounding
