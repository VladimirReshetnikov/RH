import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFixedColumnsSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveAction

/-! # Class functions fixed by fibre translations

Moving a point within its class fixes each indicator of a class.
The calculation works for all maps preserving the class label. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 19900

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalProjectedEnergy (fixesColumns)
open RationalProjectedEnergy.Regular (pointAction pointAction_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q : PTm 2} {N x w m d i r : PTm n}

def staysInClass (P q : PTm 2) (m u w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let j := inst2 P (var 0) (Syn.shift u)
    lt j (Syn.shift m) ⋏ (inst2 q j (Syn.shift w) ≐ inst2 q (var 0) (Syn.shift w)))

def preservesClasses (P q : PTm 2) (N m x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    staysInClass P q (Syn.shift m) (pairT (var 0) (Syn.shift x)) (Syn.shift w))

ipra_subst staysInClass [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst preservesClasses [Syn.shift_subst,Syn.subst_shift,subst_staysInClass,subst_pairT]

theorem staysInClass_at {u : PTm n} (h : Γ ⊢[PRAAx] staysInClass P q m u w) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (inst2 P r u) m ⋏ (inst2 q (inst2 P r u) w ≐ inst2 q r w) := by
  ipra_elim h at r with [hr] using [staysInClass,subst_inst2]

theorem class_pullback_fixed (d : PTm n) {u : PTm n} (h : Γ ⊢[PRAAx] staysInClass P q m u w) :
    Γ ⊢[PRAAx] matEq (matMul (rows P m m u) (rows q m d w) m m d) (rows q m d w) m d := by
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [h] using [subst_staysInClass,subst_rows,subst_matMul,subst_cell,subst_rationalEq]
  have e := staysInClass_at h hr
  refine rationalEq_trans (pullback_at _ hr hj e.andE₁) (rationalEq_of_eq ?_)
  exact ipra_chain [rows_at q _ _ _ e.andE₁,cell_congr (.eqRefl _) e.andE₂ (.eqRefl _),
    ← rows_at q _ _ _ hr]

theorem class_fixedColumns (d : PTm n) (h : Γ ⊢[PRAAx] preservesClasses P q N m x w) :
    Γ ⊢[PRAAx] fixesColumns (pointAction P) N (pairT m x) (rows q m d w) m d := by
  unfold fixesColumns
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT,subst_rows]
  ipra_rw [pointAction_at] using [subst_matEq,subst_matMul]
  exact class_pullback_fixed _ (h.allOpen.wk.impE hi)

#print axioms staysInClass_at
#print axioms class_pullback_fixed
#print axioms class_fixedColumns

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
