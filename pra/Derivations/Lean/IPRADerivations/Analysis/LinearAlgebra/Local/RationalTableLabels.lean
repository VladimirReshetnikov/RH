import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductImage
import IPRADerivations.Core.Descent
import IPRADerivations.Core.MultiSums

/-! # Reading a label action from the class of a table row

Inside the reserved interval, multiplication moves the class by
the complementary kernel. A label law for that move therefore
applies to the product row. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def tableLabels (E e d D v : PTm 1) (act : PTm 3) : PTm 3 :=
  inst3 act (indexClass (inst1 E (var 2)) (inst1 e (var 2)) (inst1 d (var 2))
    (inst1 D (var 2)) (inst1 v (var 2)) (var 0)) (var 1) (var 2)

theorem tableLabels_at (E e d D v : PTm 1) (act : PTm 3) (r j : PTm 1) :
    inst3 (tableLabels E e d D v act) r j (var 0) =
      inst3 act (indexClass E e d D v r) j (var 0) := by
  change Syn.subst ![r,j,var 0] (tableLabels E e d D v act) = _
  simp only [tableLabels,subst_inst3,subst_indexClass,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v C r j z : PTm 1}
    {act : PTm 3} {p : PTm 2}

theorem product_label (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v))
    (hact : Γ ⊢[PRAAx] inst3 act (kernelAddress E e d D S m (indexClass E e d D v r)) j (var 0) ≐
      inst2 p (inst3 act (indexClass E e d D v r) j (var 0)) z) :
    Γ ⊢[PRAAx] inst3 act (indexClass E e d D v (tableProduct E e d D A T S m C v r)) j (var 0) ≐
      inst2 p (inst3 act (indexClass E e d D v r) j (var 0)) z := by
  ipra_rcases product_image ord a pair h as ⟨_,_,_,_,label⟩
  exact (congrInst3 act label (.eqRefl j) (.eqRefl (var 0))).eqTrans hact

#print axioms tableLabels_at
#print axioms product_label

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
