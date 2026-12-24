import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetGrid

/-! # Restrict a test on a translated box to a lattice coset

The reference column Y specifies the coset. The test on a word v
computes the label of the translated point directly, with no
separate word for the offset. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations

open RationalIntegralAdjugate (weight subst_weight)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSignedInteger (natCode subst_natCode)

def point {n : ℕ} (C d L c v : PTm n) :=
  matSub (RationalDigitColumns.column d (L*c) v) (scaleMat (natCode c) C d one) d one

ipra_subst point [subst_matSub,RationalDigitColumns.subst_column,subst_scaleMat,subst_natCode]

def restrict (F : PTm 2) (A C Y d L : PTm 1) : PTm 2 :=
  let u := (var 1 : PTm 2)
  let B := inst1 A u
  let m := inst1 d u
  let X := point (inst1 C u) m (inst1 L u) (weight B m) (var 0)
  eqb (code B m (inst1 Y u)) (code B m X) * F

theorem restrict_at (F : PTm 2) (A C Y d L v : PTm 1) :
    inst2 (restrict F A C Y d L) v (var 0) =
      eqb (code A d Y) (code A d (point C d L (weight A d) v)) * inst2 F v (var 0) := by
  simp only [restrict,inst2,PTm.subst_mul,subst_eqb,subst_code,subst_point,subst_weight,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms subst_point
#print axioms restrict_at

end LeanProofs.IPRA.Analysis.RationalCosetCode
