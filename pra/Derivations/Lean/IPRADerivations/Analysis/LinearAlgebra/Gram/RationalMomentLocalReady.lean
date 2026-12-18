import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Numerical hypotheses for estimates on individual terms

The geometry of a term and its two norm estimates do not involve
the final scale of the diagonal scan. Set its denominator to one
and choose a numerator covering both the frame and the identity.
The comparison used for the actual scan is independent of this choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts)
open SpreadLinkConditions (tests)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a : MomentParameters n}

def localParameters (a : MomentParameters n) :=
  { a with L := one, R := a.amount+a.identityAmount }

theorem local_ready (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (hp : Γ ⊢[PRAAx] le one a.P) (hc : Γ ⊢[PRAAx] le one a.C)
    (count : Γ ⊢[PRAAx] le (a.P*a.C) a.identityAmount)
    (dim : Γ ⊢[PRAAx] le a.C (pw a.b (two*(a.k*a.f)))) :
    Γ ⊢[PRAAx] a.localParameters.ready (identityMat a.m) := by
  have arith := h.andE₁
  have size : Γ ⊢[PRAAx] le (a.k+(two*a.ρ+one)) a.b := by
    unfold tests at arith
    ipra_rcases arith as ⟨_,_,_,_,_,hk,_,wb,_,small⟩
    unfold lifts SpreadBesselColumns.extra at small
    ipra_le! with [small,hk,wb]
  have m := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_mul _ _ hp hc) count)
  let R := a.amount+a.identityAmount
  have space : Γ ⊢[PRAAx] le R (R*(a.m*a.m)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left R (Common.one_le_mul _ _ m m))
  have hb := le_trans Common.one_le_two (a.base_room h).andE₁
  have capacity := Common.one_le_mul _ _ (pw_one_le hb (quo (a.k*a.f) (num 3))) price.andE₁
  have budget := mul_le_mul_right (R*(a.m*a.m)) capacity
  refine .andI (RationalIdentityMetric.sym _) (.andI (RationalIdentityMetric.pivots _)
    (.andI h (.andI (.andI price.andE₁ (.andI ?_ (Frame.allowance a.B a.m arith size hc)))
      (.andI hc (.andI hp (.andI (le_refl _) (.andI count
        (.andI dim (.andI ?_ price.andE₂)))))))))
  · exact le_trans (mul_le_mul_left one (le_trans (le_add_right _ _) space))
      (le_congr (.eqRefl _) (mul_assoc _ _ _) budget)
  exact le_congr (one_mul _).eqSymm (.eqRefl _) (le_trans (le_add_left _ _) space)

#print axioms local_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters
