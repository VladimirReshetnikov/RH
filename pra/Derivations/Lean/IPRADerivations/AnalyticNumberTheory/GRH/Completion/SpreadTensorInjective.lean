import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTensor

/-! The signed tensor transform has trivial kernel. The conclusion
uses equality of signed values, so it applies to unreduced integer
codes as well as the canonical vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorInjective

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open SpreadRamifiedArray (norm unpack)
open SpreadRamifiedDifference (square square_at)
open SpreadRamifiedTensor (tensor lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vanishes (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (unpack.val (var 0) (Syn.shift x)) (ZT.ofNat zero))

theorem norm_zero (N x : PTm n) (h : Γ ⊢[PRAAx] vanishes N x) :
    Γ ⊢[PRAAx] norm N x ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hi]
  rw [square_at]
  have eq := (zabs_congr (ZT.toZ_eq (h.allOpen.wk.impE hi))).eqTrans (zabs_ofNat zero)
  exact (congrMul eq eq).eqTrans (zero_mul _)

theorem coordinate (N x j : PTm n) (h : Γ ⊢[PRAAx] norm N x ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (unpack.val j x) (ZT.ofNat zero) := by
  have fit := le_congr (.eqRefl _) (h.eqTrans (zero_mul zero).eqSymm)
    (sum_term_le (square unpack) hj)
  rw [square_at] at fit
  have mag := le_antisymm (Common.le_of_sq_le fit) (zero_le _)
  have agree := le_antisymm (Common.add_eq_zero_left mag) (Common.add_eq_zero_right mag)
  apply ZT.derive
  simp only [ZT.toZ,natEq agree]
  simp [ZT.ofNat]

theorem kernel (c z f x j : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (image : Γ ⊢[PRAAx] vanishes (c*pw (succ z) f) (tensor c z f x))
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] ZT.eq (unpack.val j x) (ZT.ofNat zero) := by
  have bound := lower c z f x hc hz
  have eq := norm_zero _ _ image
  ipra_rw [eq,mul_zero,mul_zero] at bound
  exact coordinate _ _ _ (le_antisymm bound (zero_le _)) hj

#print axioms kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorInjective
