import IPRADerivations.Analysis.LinearAlgebra.Local.RationalExceptionalImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingValues

/-! # Integral values on every exceptional column before selecting test rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalExceptionalImage

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting.Adapted (choose extraCoords extra_contains)
open RationalMatrixAlgebra
open RationalPairingValues (values_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B G W e m a : PTm n}

theorem exceptional_coordinates (F b : PTm n) (ib : Γ ⊢[PRAAx] integerRect B e m)
    (values : Γ ⊢[PRAAx] matEq (matMul G W e a m) B e m) :
    let c := choose F W b a m
    let d := choose G c.first e a c.p
    let R := matMul B (extraCoords F G b e W a m) e m d.q
    Γ ⊢[PRAAx] integerRect R e d.q ⋏ matEq (matMul G d.last e a d.q) R e d.q := by
  intro c d R
  have h := extra_contains (Γ := Γ) F G b e W a m
  have v := values_mul ib values h.andE₁
  exact .andI v.andE₁ (matEq_trans (matMul_congr_right G e a d.q (matEq_symm h.andE₂)) v.andE₂)

#print axioms exceptional_coordinates

end LeanProofs.IPRA.Analysis.RationalExceptionalImage
