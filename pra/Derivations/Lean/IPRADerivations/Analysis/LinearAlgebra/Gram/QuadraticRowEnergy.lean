import IPRADerivations.Algebra.QuadraticRectangleBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowVector
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortInteger

/-! # From trace energy to a box of integral coefficients

A row of f quadratic coefficients has 2f signed coordinates. If
the diagonal of the inverse Gram matrix is bounded by one, a
single quadratic form estimate bounds them all, in both signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPositiveDefiniteInverse
  (quadForm subst_quadForm ratInv subst_ratInv short_integer_coordinate)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalSignedInteger (natCode subst_natCode)
open RationalDeterminantOrder (diagLe subst_diagLe)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitDual (H m : PTm n) :=
  symmetric H m ⋏ positivePivots H m ⋏ diagLe (ratInv H m) (identityMat m) m

ipra_subst unitDual [subst_symmetric,subst_positivePivots,subst_diagLe,subst_ratInv,subst_identityMat]

def rowEnergy (A : QBody) (H b f x i : PTm n) :=
  rationalLE (quadForm H (rowVector A f x i) (two*f)) (natCode (b*b))

ipra_subst rowEnergy [subst_rationalLE,subst_quadForm,subst_rowVector,subst_natCode]

def boundedEnergy (A : QBody) (H b M f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    rowEnergy A (Syn.shift H) (Syn.shift b) (Syn.shift f) (Syn.shift x) (var 0))

ipra_subst boundedEnergy [subst_rowEnergy]

theorem row_small (A : QBody) (H b f x i j : PTm n)
    (d : Γ ⊢[PRAAx] unitDual H (two*f)) (e : Γ ⊢[PRAAx] rowEnergy A H b f x i)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] le (IntOrder.zabs (A.cell i j x).re) b ⋏
      le (IntOrder.zabs (A.cell i j x).im) b := by
  have c := row_vector_at A f x i j hj
  have t := lt_congr (.eqRefl _) (mul_comm f two) (Order.mul_add_lt_mul hj (le_refl two))
  have s := lt_congr (add_zero _) (mul_comm f two) (Order.mul_add_lt_mul hj Common.one_le_two)
  exact .andI (short_integer_coordinate H _ _ _ b _ d.andE₁ d.andE₂.andE₁ d.andE₂.andE₂ e s c.andE₁)
    (short_integer_coordinate H _ _ _ b _ d.andE₁ d.andE₂.andE₁ d.andE₂.andE₂ e t c.andE₂)

theorem rect_small_of_energy (A : QBody) (H b M f x : PTm n)
    (d : Γ ⊢[PRAAx] unitDual H (two*f)) (e : Γ ⊢[PRAAx] boundedEnergy A H b M f x) :
    Γ ⊢[PRAAx] rectSmall A b M f x := by
  unfold rectSmall
  ipra_enter [_hi] with [d] using [subst_unitDual]
  have r := e.allImpOpen
  ipra_enter [hj] with [d,r] using [subst_rowEnergy,subst_unitDual]
  exact row_small A _ _ _ _ _ _ d r hj

#print axioms subst_unitDual
#print axioms subst_boundedEnergy
#print axioms row_small
#print axioms rect_small_of_energy

end LeanProofs.IPRA.QBody
