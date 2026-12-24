import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMask
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowIndex

/-! # Two ways to count rows in selected classes

Test the label and size in the ordered list, or read a cell
in the rectangle of retained classes at the smaller cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (sel)
open FilteredEnumerationCode (subst_sel)
open BooleanBits (Bit band_bit band_iff)

def test (u : ClassMask) (v t : PTm 1) : PTm 2 :=
  let up (s : PTm 1) := inst1 s (var 1)
  let a := indexClass (up u.E) (up u.e) (up u.d) (up u.D) (up v) (var 0)
  let s := indexSize (up u.E) (up u.e) (up u.d) (up u.D) (up v) (var 0)
  eqb (inst2 u.f a (var 1)) (up u.b) * eqb (monus s (up t)) zero

def cells (u : ClassMask) (t : PTm 1) : PTm 2 :=
  let up (s : PTm 1) := inst1 s (var 1)
  let W := up (wordLimit u.e u.d u.D t)
  let a := sel u.keep (quo (var 0) W) (up (classLimit u.d u.D)) (var 1)
  classRow (up u.E) (up u.e) (up u.d) (up u.D) (up t) a (rem (var 0) W)

theorem test_at (u : ClassMask) (v t r : PTm 1) :
    inst2 (u.test v t) r (var 0) =
      eqb (inst2 u.f (indexClass u.E u.e u.d u.D v r) (var 0)) u.b *
        eqb (monus (indexSize u.E u.e u.d u.D v r) t) zero := by
  change Syn.subst ![r,var 0] (u.test v t) = _
  simp only [test,subst_inst2,PTm.subst_mul,PTm.subst_monus,PTm.subst_zero,subst_eqb,
    subst_indexClass,subst_indexSize,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem cells_at (u : ClassMask) (t z : PTm 1) :
    inst2 (u.cells t) z (var 0) =
      classRow u.E u.e u.d u.D t (u.address (quo z (wordLimit u.e u.d u.D t))) (rem z (wordLimit u.e u.d u.D t)) := by
  simp only [cells,inst2,subst_classRow,subst_sel,quo,rem,subst_ap2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  rfl

variable {Γ : List (Fm PTm 1)} {u : ClassMask} {v t a k r z : PTm 1}

theorem test_bit (u : ClassMask) (v t r : PTm 1) :
    Γ ⊢[PRAAx] Bit (inst2 (u.test v t) r (var 0)) := by
  rw [test_at]
  exact band_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)

theorem test_iff (u : ClassMask) (v t r : PTm 1) :
    Γ ⊢[PRAAx] Fm.iff (inst2 (u.test v t) r (var 0) ≐ one)
      ((inst2 u.f (indexClass u.E u.e u.d u.D v r) (var 0) ≐ u.b) ⋏
        le (indexSize u.E u.e u.d u.D v r) t) := by
  rw [test_at]
  refine (band_iff (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)).iffTrans ?_
  exact .iffI (.impI (.andI (Common.eq_of_eqb Prf.hyp0.andE₁) (Common.eq_of_eqb Prf.hyp0.andE₂)))
    (.impI (.andI (eqb_of_eq Prf.hyp0.andE₁) (eqb_of_eq Prf.hyp0.andE₂)))

#print axioms test_at
#print axioms cells_at
#print axioms test_bit
#print axioms test_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
