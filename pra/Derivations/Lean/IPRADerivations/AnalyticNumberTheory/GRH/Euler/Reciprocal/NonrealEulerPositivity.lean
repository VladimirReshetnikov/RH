import IPRADerivations.Analysis.Polynomials.RootFinding.GaussianRootAlgebra
import IPRADerivations.Core.IntCertificates

/-! Cleared nonnegativity for the Euler combination with coefficients
3, 4, and 1. All certificates are signed arithmetic in object iPRA. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerPositivity

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (re im mul normSq normSq_eval)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The prime-power coefficient with the reference Gaussian denominator cleared. -/
def coefficient (D a b : PTm n) : ZT n :=
  ZT.ofNat (num 3*D*D) + ZT.ofNat (num 4*D)*re a + re b

/-- A unit-circle excess E and a real square-readback error F can be
paid directly in the signed prime-power coefficient. -/
theorem coefficient_nonnegative (D a b E F : PTm n)
    (hNorm : Γ ⊢[PRAAx] le (normSq a) (D*D+E))
    (hSquare : Γ ⊢[PRAAx] zle (re (mul a a)) (re b + ZT.ofNat F)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (coefficient D a b + ZT.ofNat (E+F)) := by
  let w : ZT n := ZT.ofNat D+re a
  refine zle_of_comb (2*(ZT.toZ Γ w)^2+sl hNorm+zsl hSquare) ?_ ?_
  · simp only [w,coefficient,sl_def,zsl_def,normSq_eval,
      LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_mul,
      ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
    ipra_simps
    ring
  · exact nn_add (nn_add (nn_mul (by znn) (nn_zsq w)) (nn_sl hNorm)) (nn_zsl hSquare)

/-- The exact coefficient is nonnegative for a Gaussian value of
magnitude at most its denominator. -/
theorem exact_coefficient_nonnegative (D a : PTm n)
    (hNorm : Γ ⊢[PRAAx] le (normSq a) (D*D)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (coefficient D a (mul a a)) := by
  have hNorm' := le_congr (.eqRefl _) (add_zero _).eqSymm hNorm
  have square : Γ ⊢[PRAAx] zle (re (mul a a)) (re (mul a a) + ZT.ofNat zero) :=
    zle_of_toZ zero (by simp only [ZT.toZ_add,ZT.toZ_ofNat])
  have valid := coefficient_nonnegative D a (mul a a) zero zero hNorm' square
  refine zle_of_comb (zsl valid) ?_ (nn_zsl valid)
  simp only [zsl_def,ZT.toZ_add,ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The cleared real part of
3/(1-r) + 4z/(1-rz) + z²/(1-rz²) for a unit complex z,
where r=T/(T+V) and Re(z)=(U-W)/(U+W). -/
def factorNumerator (T V U W : PTm n) : ZT n :=
  let D := ZT.ofNat (T+V)
  let L := ZT.ofNat (U+W)
  let X := ZT.ofNat U-ZT.ofNat W
  let Y := ZT.ofNat two*X*X-L*L
  let t := ZT.ofNat T
  let v := ZT.ofNat V
  let C := D*D+t*t
  let A := L*C-ZT.ofNat two*t*D*X
  let B := L*L*C-ZT.ofNat two*t*D*Y
  ZT.ofNat (num 3)*A*B+v*(ZT.ofNat (num 4)*(X*D-t*L)*B+(Y*D-t*L*L)*A)

/-- A positive polynomial certificate for the cleared Euler factor.
The sole mixed term with a negative coefficient is paid by the
square of 2W-5U. -/
theorem factor_numerator_nonnegative (T V U W : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (factorNumerator T V U W) := by
  let diff : ZT n := ZT.ofNat (two*W) - ZT.ofNat (num 5*U)
  let S := num 8*U*U*W*V*V*V*V
    +num 8*U*U*U*V*V*V*V
    +num 16*T*T*V*V*U*W*W
    +num 224*T*T*T*V*U*W*W
    +num 192*T*T*T*T*U*W*W
    +num 128*T*T*V*V*U*U*W
    +num 16*T*T*V*V*W*W*W
    +num 62*T*V*V*V*U*U*W
  let C := two*T*V*V*V*W
  refine zle_of_comb (𝔞(S)+𝔞(C)*(ZT.toZ Γ diff)^2) ?_ (nn_add (nn_term S) (nn_mul (nn_term C) (nn_zsq diff)))
  simp only [factorNumerator,S,C,diff,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerPositivity
