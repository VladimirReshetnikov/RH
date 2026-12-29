import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMean

/-! # Chart entries reached by a nonzero vector

A vector reaching a destination contributes one to its count. In
particular, the coordinate column witnesses the return to the starting
vertex when every nonzero point on that line fixes it. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {p t Z x l i j : PTm n}

theorem chartRow_hit (hz : Γ ⊢[PRAAx] lt Z (pw p t)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero))
    (dest : Γ ⊢[PRAAx] inst2 g Z x ≐ l) :
    Γ ⊢[PRAAx] neg (inst2 (chartRow g) l (chartData p t x) ≐ zero) := by
  have bit := (destinationBit_nonzero g x l nz).eqTrans (eqb_of_eq dest)
  exact OrderTactics.ne_zero_of_one_le (le_congr bit (chartRow_at g p t x l).eqSymm
    (term_le_sum (destinationBit g) (x := pairT x l) hz))

theorem chartRow_self (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (fixes : Γ ⊢[PRAAx] lineValue g p t i x j) :
    Γ ⊢[PRAAx] neg (inst2 (chartRow g) j (chartData p t x) ≐ zero) := by
  have u := le_trans Common.one_le_two hp
  have hz := lt_congr (.eqRefl _) (Common.pw_one (pw p t)) (basisColumn_lt t i one u)
  have nz := slice_ne_zero hp (basisColumn_retraction hp hi)
  refine chartRow_hit hz nz (lineValue_at fixes hz nz ?_)
  unfold onCoordinateLine
  ipra_enter [hk,ne] with [hp,u] using [subst_entry,subst_basisColumn]
  exact basisColumn_other u hp hk (Order.ne_symm ne)

#print axioms chartRow_hit
#print axioms chartRow_self

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
