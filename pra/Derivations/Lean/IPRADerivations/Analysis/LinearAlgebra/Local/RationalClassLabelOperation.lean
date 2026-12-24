import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLookup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPrograms

/-! # Applying an operation to the finite tag image

The first argument is a class address. Decode the input label to
supply the second address. The resulting label is always in range,
and it is exact when a class with the requested tags exists. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses

variable {Γ : List (Fm PTm 1)} {b : ClassImage} {a u l j : PTm 1} {P Q : PTm 3}

def operation (b : ClassImage) (P Q : PTm 3) : PTm 3 :=
  let u := inst2 b.decoder (var 1) (var 2)
  let applyTag (f : PTm 3) := inst3 f (var 0) u (var 2)
  pairNumber (b.column b.F) (b.column b.G) (inst1 b.rows (var 2))
    (applyTag P) (applyTag Q) (var 2)

theorem operation_at (b : ClassImage) (P Q : PTm 3) (a j : PTm 1) :
    inst3 (b.operation P Q) a j (var 0) =
      b.lookup (inst3 P a (b.decode j) (var 0)) (inst3 Q a (b.decode j) (var 0)) := by
  change Syn.subst ![a,j,var 0] (b.operation P Q) = _
  simp only [operation,lookup,subst_pairNumber,subst_inst3,subst_inst2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var,decoder_at]

theorem operation_lt (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) (P Q : PTm 3) (a j : PTm 1) :
    Γ ⊢[PRAAx] lt (inst3 (b.operation P Q) a j (var 0)) b.card := by
  rw [operation_at]
  exact lookup_lt ord _ _

theorem operation_eq (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (on : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D u ≐ one)
    (f : Γ ⊢[PRAAx] inst2 b.F u (var 0) ≐ inst3 P a (b.decode j) (var 0))
    (g : Γ ⊢[PRAAx] inst2 b.G u (var 0) ≐ inst3 Q a (b.decode j) (var 0)) :
    Γ ⊢[PRAAx] inst3 (b.operation P Q) a j (var 0) ≐ b.label u := by
  rw [operation_at]
  exact lookup_eq ord on f g

#print axioms operation_at
#print axioms operation_lt
#print axioms operation_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
