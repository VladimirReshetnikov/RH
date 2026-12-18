import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGauge

/-!
# Multiplication in the lattice gauge

When Y commutes with W, the row lattice filtration for powers
of W satisfies v(XY) ≥ v(X)+v(Y). Both X and Y may be singular.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open Polynomials.Valuations
open RationalBlockTriangular (matAdd matMul_zero_left matMul_zero_right integralRect_matAdd)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d X Y Z u v w r s t : PTm n}

theorem measured_mul (a : Γ ⊢[PRAAx] valid p W m d)
    (c : Γ ⊢[PRAAx] commutes Y W m) (x : Γ ⊢[PRAAx] measured p W m d X u r)
    (y : Γ ⊢[PRAAx] measured p W m d Y v s)
    (z : Γ ⊢[PRAAx] measured p W m d (matMul X Y m m m) w t) :
    Γ ⊢[PRAAx] valLE (valAdd u v) w := by
  ipra_cases x as [ix,fx] with [a,c,y,z]
  · exact valLE_inf_right _ (zero_inf a z (matEq_trans
      (matMul_congr_left _ _ _ _ ix.andE₂) (matMul_zero_left _ _ _ _)))
  ipra_cases y as [iy,fy] with [a,c,fx,z]
  · exact valLE_inf_right _ (zero_inf a z (matEq_trans
      (matMul_congr_right _ _ _ _ iy.andE₂) (matMul_zero_right _ _ _ _)))
  have h := depth_mul a.andE₁ a.andE₂.andE₂.andE₁ c fx.andE₂.andE₁ fy.andE₂.andE₁
  have hd := a.andE₂.andE₁
  refine valLE_trans (valAdd_mono fx.andE₁.andE₁ fy.andE₁.andE₁)
    (valLE_trans (valAdd_valFin _ _ _ _ hd hd).andE₁ (valLE_trans ?_ (le_of_depth a z h)))
  exact valLE_valFin _ _ _ _ (Common.one_le_mul _ _ hd hd) hd (by ipra_le sl (le_refl zero))

theorem gauge_mul (a : Γ ⊢[PRAAx] valid p W m d)
    (c : Γ ⊢[PRAAx] commutes Y W m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valLE (valAdd (gauge p W m d X) (gauge p W m d Y)) (gauge p W m d (matMul X Y m m m)) :=
  measured_mul a c (gauge_measured a x) (gauge_measured a y)
    (gauge_measured a (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y))

theorem gauge_add (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valLE (valMin (gauge p W m d X) (gauge p W m d Y)) (gauge p W m d (matAdd X Y m m)) :=
  ultrametric a (gauge_measured a x) (gauge_measured a y)
    (gauge_measured a (integralRect_matAdd _ _ _ _ _ a.andE₁ x y)) (.orI₁ (matEq_refl _ _ _))

theorem gauge_horner (a : Γ ⊢[PRAAx] valid p W m d)
    (c : Γ ⊢[PRAAx] commutes Y W m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m) (z : Γ ⊢[PRAAx] integralRect p Z m m) :
    Γ ⊢[PRAAx] valLE (valMin (gauge p W m d Z) (valAdd (gauge p W m d X) (gauge p W m d Y)))
      (gauge p W m d (matAdd Z (matMul X Y m m m) m m)) :=
  valLE_trans (valMin_mono (valLE_refl _) (gauge_mul a c x y))
    (gauge_add a z (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y))

#print axioms gauge_mul
#print axioms gauge_add
#print axioms gauge_horner

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
