import IPRADerivations.Algebra.FiniteSeries.EvenImage
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # A linear retraction of the quadratic extension

The even and odd parts span the extension as a module over the image.
The argument requires no division by two and no reduction of γ^(2D)
beyond the given homomorphism law. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
theorem monic_linear_mul_of_square (f j : PTm 2) (q D R S J r s x y U B A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f U x ≐
      coeffPower q J r s (basis q J one) two)
    (add : Γ ⊢[PRAAx] coeffAdditive j q J D y) (scale : Γ ⊢[PRAAx] homNatScale j q J q D y)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q D x y)
    (kill : Γ ⊢[PRAAx] killsImage f j q D J r s x y (basis q J one)) :
    Γ ⊢[PRAAx] linearMul f j q D R S J r s x y B A := by
  have pos := le_trans Common.one_le_two hq
  refine linear_mul_of_one _ _ _ _ _ _ _ _ _ _ _ _ _ pos scale ?_
  refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _ (coordinate_basis_sum q J B hq).eqSymm ?_
  refine linear_mul_sum f j basisSumBody _ _ _ _ _ _ _ _ _ _ _ _ pos add ?_
  ipra_enter [hi] with [hq,pos,hD,hR,hJ,hr,hom,hx,scale,ret,kill]
    using [subst_linearMul,subst_inst2,subst_coeffHom,subst_coeffPower,subst_basis,
      subst_homNatScale,subst_coeffRetraction,subst_killsImage,pw]
  refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _ (coordinate_basis_at _ _ _ _) ?_
  refine linear_mul_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos scale ?_
  refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _
    (generator_power _ _ _ (Syn.shift s) _ hq hJ hr hi).eqSymm ?_
  exact linear_mul_square_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR
    (le_trans Common.one_le_two hJ) hr hom hx ret kill

theorem monic_shifted_linear_mul (f j : PTm 2) (q D R S J r s x y B A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      shiftedSquare q J r s (basis q J one))
    (add : Γ ⊢[PRAAx] coeffAdditive j q J D y) (scale : Γ ⊢[PRAAx] homNatScale j q J q D y)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q D x y)
    (kill : Γ ⊢[PRAAx] killsImage f j q D J r s x y (basis q J one)) :
    Γ ⊢[PRAAx] linearMul f j q D R S J r s x y B A :=
  monic_linear_mul_of_square f j q D R S J r s x y _ B A hq hD hR hJ hr hom
    (map_shifted_minus_one f q D R S J r s _ _ x hq hD hR (le_trans Common.one_le_two hJ) hr hom hx)
    add scale ret kill

omit [ModularCoefficients] in
theorem monic_linear_of_square (f j : PTm 2) (q D R S J r s x y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f U x ≐
      coeffPower q J r s (basis q J one) two)
    (add : Γ ⊢[PRAAx] coeffAdditive j q J D y) (scale : Γ ⊢[PRAAx] homNatScale j q J q D y)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q D x y)
    (kill : Γ ⊢[PRAAx] killsImage f j q D J r s x y (basis q J one)) :
    Γ ⊢[PRAAx] coeffLinear f j q D R S J r s x y := by
  refine .andI add.andE₁ (.andI add.andE₂ ?_)
  ipra_enter with [hq,hD,hR,hJ,hr,hom,hx,add,scale,ret,kill] using [subst_linearMul,
    subst_inst2,subst_coeffHom,subst_coeffPower,subst_basis,subst_coeffAdditive,subst_homNatScale,
    subst_coeffRetraction,subst_killsImage,pw]
  exact monic_linear_mul_of_square _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom hx add scale ret kill

theorem even_linear (f : PTm 2) (q D R S r s x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      shiftedSquare q (two*D) r s (basis q (two*D) one)) :
    Γ ⊢[PRAAx] coeffLinear f evenRetraction q D R S (two*D) r s x (evenShiftData q D R S) := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  have hJ := doubled_degree D d
  have add := even_additive q D R S (generatorMinusOne q D R S) pos
  have scale := even_scale q D R S (generatorMinusOne q D R S) pos
  have ret := even_retraction f _ _ _ _ _ _ _ hq hD hR hr hom hx
  have kill := even_kills_image f _ _ _ _ _ _ (generatorMinusOne q D R S) _ hq hD hR hr hom hx
  exact monic_linear_of_square f evenRetraction _ _ _ _ _ _ _ _ _ _ hq d hR hJ hr hom
    (map_shifted_minus_one f _ _ _ _ _ _ _ _ _ _ hq d hR (le_trans Common.one_le_two hJ) hr hom hx)
    add scale ret kill

theorem even_split_linear (f : PTm 2) (q D R S r s x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      shiftedSquare q (two*D) r s (basis q (two*D) one)) :
    Γ ⊢[PRAAx] splitCoeffMap f evenRetraction q D R S (two*D) r s x (evenShiftData q D R S) ⋏
      coeffLinear f evenRetraction q D R S (two*D) r s x (evenShiftData q D R S) :=
  .andI (even_split f _ _ _ _ _ _ _ hq hD hR hr hom hx)
    (even_linear f _ _ _ _ _ _ _ hq hD hR hr hom hx)

#print axioms monic_linear_mul_of_square
#print axioms monic_shifted_linear_mul
#print axioms monic_linear_of_square
#print axioms even_linear
#print axioms even_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
