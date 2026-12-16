import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithCompletion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateGain

/-! # Sharpness of the common denominator bound

The row lattice valuation of V is the best possible gain when every
auxiliary column is charged the same denominator exponent b of T.
A prime-dependent Smith completion attains this valuation and tests
the estimate for every such T. This places no restriction on gains
obtained by exploiting the actual auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (ratio)
open RationalMatrixAlgebra
open RationalLocalInversion (scaleMat wellFormedRect_scaleMat scaleMat_mul_right)
open RationalLocalLattice (hasFullColRank rowLatticeVal filteredRowCost)
open RationalLocalOptimalCarry (rowLatticeVal_congr_matEq auxClearCost_le_mul_of_scaled_integral)
open RationalLocalDefect (raw_stack_defect_eq filtered_stack_defect_eq filtered_defect_le_raw_defect)
open RationalSmithCompletion (smith_completion)
open PolynomialBisection (zle_congr zle_antisym zle_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem short_gain_le (p T V M u c b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (full : Γ ⊢[PRAAx] hasFullColRank p V (u+c) u)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) T M (u+c)) M (u+c)) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T V M (u+c) u) M u ⋏
      zle (shortGain p T V M (u+c) u c b) (rowLatticeVal p V (u+c) u) := by
  let N := u+c
  let Z := RationalSmithCompletion.tail p V u c
  have test := smith_completion p V u c hp full
  have clear := integralRect_congr_matEq p _ _ M c hp
    (wellFormedRect_scaleMat _ _ _ _) (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
    (integralRect_matMul _ _ _ _ _ _ hp int test.andE₁)
  have cost := auxClearCost_le_mul_of_scaled_integral p T Z M N c b hp size clear
  have nz := test.andE₂.andE₁
  have raw := raw_stack_defect_eq p T V Z M u c hp size rank nz
  have filt := filtered_stack_defect_eq p T V Z M u c hp size rank nz
  have cmp := filtered_defect_le_raw_defect p T V Z M u c hp size rank nz
  have gap := zle_congr rfl (ZT.toZ_eq raw.andE₂.andE₂.andE₂).symm
    (zle_trans filt.andE₂.andE₂.andE₁ cmp)
  refine .andI raw.andE₁ (zle_congr rfl (ZT.toZ_eq test.andE₂.andE₂) ?_)
  unfold shortGain
  unfold filteredRowCost at gap
  ipra_zle zsl gap + sl cost

theorem short_gain_identity (p V u c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (full : Γ ⊢[PRAAx] hasFullColRank p V (u+c) u) :
    let N := u+c
    Γ ⊢[PRAAx] ZT.eq (shortGain p (identityMat N) V N N u c zero) (rowLatticeVal p V N u) := by
  intro N
  let I := identityMat N
  have rows := identity_rows p N hp
  have clear := RationalLocalInversion.integralRect_scaleMat _ _ _ _ _ hp
    (RationalPrimeValuationOrder.integral_ratio_zero p zero hp) (integralRect_identityMat p N hp)
  have bound := short_gain_le p I V N u c zero hp (le_refl N) full rows.andE₁ clear
  have same := rowLatticeVal_congr_matEq _ _ _ _ _ hp (le_add_right u c) (matMul_id_left V N u) bound.andE₁
  refine zle_antisym bound.andE₂ (zle_congr (ZT.toZ_eq same.andE₂) rfl ?_)
  unfold shortGain
  ipra_zle zsl rows.andE₂

#print axioms short_gain_le
#print axioms short_gain_identity

end LeanProofs.IPRA.Analysis.RationalGramDefect
