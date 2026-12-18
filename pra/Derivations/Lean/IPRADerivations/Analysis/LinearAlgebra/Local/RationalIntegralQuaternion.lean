import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFourSquareFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoIntegral

/-! # Integral Gram factors from the four-square identity -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalQuaternion

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_hcat integer_vcat)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalTwoByTwo (integer_square integer_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_quaternion (a b c d : PTm n) :
    Γ ⊢[PRAAx] integerRect (quaternion a b c d) (num 4) (num 4) := by
  have ha := normalize_unit_denominator (Γ := Γ) (ZT.ofNat a)
  have hb := normalize_unit_denominator (Γ := Γ) (ZT.ofNat b)
  have hc := normalize_unit_denominator (Γ := Γ) (ZT.ofNat c)
  have hd := normalize_unit_denominator (Γ := Γ) (ZT.ofNat d)
  have x := integer_square ha hb (integer_negative hb) ha
  have y := integer_square hc hd hd (integer_negative hc)
  have z := integer_square (integer_negative hc) (integer_negative hd) (integer_negative hd) hc
  have e : Γ ⊢[PRAAx] num 4 ≐ two+two := by ipra_ring
  ipra_rw [e] using [subst_integerRect]
  exact integer_vcat (integer_hcat x y) (integer_hcat z x)

theorem integer_factor (t : PTm n) : Γ ⊢[PRAAx] integerRect (factor t) (num 4) (num 4) :=
  integer_quaternion _ _ _ _

#print axioms integer_quaternion
#print axioms integer_factor

end LeanProofs.IPRA.Analysis.RationalQuaternion
