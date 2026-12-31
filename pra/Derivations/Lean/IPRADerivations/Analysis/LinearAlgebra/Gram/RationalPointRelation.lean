import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointPairTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricRows

/-! # One ternary program for the whole family of rational points

All parameters other than the row indices are functions of the same
input. On active rows the program agrees with the class comparison in
each finite table containing them. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointRelation (F : TransportLevel) (L V : PTm 2) (E a C U h K c w : PTm 1) : PTm 3 :=
  let f := fun t : PTm 1 => inst1 t (var 2 : PTm 3)
  pairTest F L V (f E) (f a) (f C) (f U) (f h) (f K) (f c) (f w) (var 0) (var 1) (var 2)

theorem pointRelation_at (F : TransportLevel) (L V : PTm 2) (E a C U h K c w : PTm 1)
    (i j z : PTm n) :
    inst3 (pointRelation F L V E a C U h K c w) i j z =
      pairTest F L V (inst1 E z) (inst1 a z) (inst1 C z) (inst1 U z) (inst1 h z)
        (inst1 K z) (inst1 c z) (inst1 w z) i j z := by
  change Syn.subst ![i,j,z] (pointRelation F L V E a C U h K c w) = _
  simp only [pointRelation,subst_pairTest,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

variable {F : TransportLevel} {L V : PTm 2} {E a C U h K c w : PTm 1} {i j z N : PTm n}

theorem pointRelation_active
    (hit : Γ ⊢[PRAAx] inst3 (pointRelation F L V E a C U h K c w) i j z ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 (isometricMask L V E a C U h) i z ≐ zero) ⋏
      neg (inst2 (isometricMask L V E a C U h) j z ≐ zero) := by
  rw [pointRelation_at] at hit
  rw [isometricMask_at,isometricMask_at]
  have both := pairTest_rows hit
  exact .andI (Common.ne_of_eqb_zero both.andE₁) (Common.ne_of_eqb_zero both.andE₂)

def familyEquivalent (F : TransportLevel) (L V : PTm 2) (N E a C U h K c i j z : PTm n) :=
  let D := familyCutoff L V N E C U h K z
  let t := paddedArg E C U h K z D
  equivalentAt F (paddedRows L V) E a (basisTraceGram E C h) U h D c (t i) (t j)

theorem pointRelation_table (F : TransportLevel) (K c w : PTm 1)
    (b : Γ ⊢[PRAAx] traceBasis (inst1 E z) (inst1 a z) (inst1 C z) (inst1 h z))
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z))
      (inst1 h z) ≐ natCode (inst1 w z))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ai : Γ ⊢[PRAAx] neg (inst2 (isometricMask L V E a C U h) i z ≐ zero))
    (aj : Γ ⊢[PRAAx] neg (inst2 (isometricMask L V E a C U h) j z ≐ zero)) :
    Γ ⊢[PRAAx] Fm.iff (inst3 (pointRelation F L V E a C U h K c w) i j z ≐ zero)
      (familyEquivalent F L V N (inst1 E z) (inst1 a z) (inst1 C z) (inst1 U z) (inst1 h z)
        (inst1 K z) (inst1 c z) i j z) := by
  rw [pointRelation_at]
  rw [isometricMask_at] at ai aj
  exact pairTest_table F (inst1 K z) (inst1 c z) b tr hi hj (eqb_of_ne ai) (eqb_of_ne aj)

#print axioms pointRelation_at
#print axioms pointRelation_active
#print axioms pointRelation_table

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
