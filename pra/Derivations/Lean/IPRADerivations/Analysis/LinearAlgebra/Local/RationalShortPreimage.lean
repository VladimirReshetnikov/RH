import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathShort
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! # An integral input with an explicit bound on its image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalColumnHeight (height)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F d H : PTm n}

/-- A prescribed height bound on the image needs only a power comparison
with the determinant. The input is the existing integral competitor. -/
theorem short_image_bound (iF : Γ ⊢[PRAAx] integerRect F d d)
    (nz : Γ ⊢[PRAAx] le one (weight F d)) (hd : Γ ⊢[PRAAx] le one d)
    (budget : Γ ⊢[PRAAx] le (weight F d) (pw H d)) :
    let v := competitor F d
    Γ ⊢[PRAAx] integerRect v d one ⋏ neg (vecZero v d) ⋏ le (height (matMul F v d d one) d) H := by
  ipra_rcases short_image iF nz hd as ⟨iv,live,_,low⟩
  exact .andI iv (.andI live (natural_power_order_reflect _ _ _ hd (le_trans low budget)))

#print axioms short_image_bound

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
