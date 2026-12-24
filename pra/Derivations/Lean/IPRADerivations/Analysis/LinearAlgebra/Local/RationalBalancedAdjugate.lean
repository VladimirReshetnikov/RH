import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedTransition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity

/-! # A uniform bound on the norm-cleared inverse of a balanced element -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l)
open RationalColumnApproximation (height_limit)
open RationalColumnHeight (height_gauge height_pos)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integer_mul)
open RationalIntegralAdjugate (integral)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalGaugeMinimum (image_adjugate)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v u w b J : PTm n}

/-- The adjugate applied to the identity represents the inverse with
its norm cleared. For a balanced input the price is linear in the norm. -/
theorem balanced_adjugate (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (hd : Γ ⊢[PRAAx] le one d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ib : Γ ⊢[PRAAx] integerRect b d one) (live : Γ ⊢[PRAAx] neg (vecZero b d))
    (small : Γ ⊢[PRAAx] balanced E d J b) :
    let y := unitInverse E e d b
    Γ ⊢[PRAAx] integerRect y d one ⋏
      le (height y d) (transitionBound d D J * norm E d b * height e d) := by
  have ir := integer_regular base ib
  have nz := norm_nonzero field live
  have iy := integer_mul (integral ir nz) ie
  have he := height_pos (unit_live field.andE₁.andE₁ hd)
  let m := maxT (height b d) (height b d)
  let Q := succ ((factor d D + one) * (J * factor d D))
  have hm := le_trans (height_pos live) (le_maxT_l _ (height b d))
  have hy : Γ ⊢[PRAAx] le (height e d) (height e d * m) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hm)
  refine .andI iy (height_limit (K := factor d D) (g := J * factor d D) (height_gauge Γ d)
    ir ie (image_adjugate e ir nz) (le_refl (norm E d b)) hm (le_refl Q) hy iy nz he ?_
    (fun iz => pair_lower field base cap hd ib small small (.eqRefl _) iz))
  intro W iw
  exact le_trans (height_product field.andE₁ base cap ib iw) (mul_le_mul_left _ (le_maxT_l _ _))

#print axioms balanced_adjugate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
