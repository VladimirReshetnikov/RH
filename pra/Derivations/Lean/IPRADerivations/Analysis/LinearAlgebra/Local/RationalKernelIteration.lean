import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProgram

/-! # Iterating the multiplication kernels at one modulus

Start with the order. At address i take the kernel inside the
current ideal if its modulus is p. Otherwise keep the ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open RationalMatrixAlgebra (identityMat condVal subst_condVal condVal_one condVal_zero)

variable (b : ClassTable) (p : PTm 1)

private def advance : PTm 3 :=
  let u := inst1 p (var 2)
  let t := inst2 b.T (var 0) (var 2)
  let m := inst2 b.m (var 0) (var 2)
  condVal (eqb m u) (idealKernel (inst1 b.E (var 2)) (var 1) (inst1 b.d (var 2)) t u) (var 1)

def layers : PTm 2 := ap2 (rec2 (identityMat b.d) (b.advance p)) (var 0) (var 1)

def layer (i : PTm 1) := inst2 (b.layers p) i (var 0)

private theorem layer_at (i : PTm 1) :
    b.layer p i = ap2 (rec2 (identityMat b.d) (b.advance p)) i (var 0) := by
  simp only [layer,layers,inst2,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable {Γ : List (Fm PTm 1)}

theorem layer_zero : Γ ⊢[PRAAx] b.layer p zero ≐ identityMat b.d := by
  rw [layer_at]
  have h := rec2_zero (Γ := Γ) (identityMat b.d) (b.advance p) (var 0 : PTm 1)
  change Γ ⊢[PRAAx] _ ≐ inst1 (identityMat b.d) (var 0) at h
  rwa [inst1_var] at h

private theorem layer_succ (i : PTm 1) :
    Γ ⊢[PRAAx] b.layer p (succ i) ≐ condVal (eqb (b.modulus i) p)
      (idealKernel b.E (b.layer p i) b.d (b.left i) p) (b.layer p i) := by
  rw [layer_at,layer_at]
  have h := rec2_succ (Γ := Γ) (identityMat b.d) (b.advance p) i (var 0)
  simp only [advance,subst_condVal,subst_eqb,subst_idealKernel,subst_inst1,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var] at h
  exact h

variable {b p} {i : PTm 1}

theorem layer_take (eq : Γ ⊢[PRAAx] b.modulus i ≐ p) :
    Γ ⊢[PRAAx] b.layer p (succ i) ≐ idealKernel b.E (b.layer p i) b.d (b.left i) p :=
  (b.layer_succ p i).eqTrans (condVal_one (eqb_of_eq eq))

theorem layer_skip (ne : Γ ⊢[PRAAx] neg (b.modulus i ≐ p)) :
    Γ ⊢[PRAAx] b.layer p (succ i) ≐ b.layer p i :=
  (b.layer_succ p i).eqTrans (condVal_zero (eqb_of_ne ne))

#print axioms layer_zero
#print axioms layer_take
#print axioms layer_skip

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
