import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueProfiles

/-! Contract an arbitrary product of two residue profiles to a sum
over the original points. Both profile parameters stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem range_at (P : Profile) (N q x i : PTm n)
    (h : Γ ⊢[PRAAx] range P N q x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 P.phase i x) q := by
  ipra_elim h at i with [hi] using [range]

theorem block_dot (f : ZB) (P W : Profile) (N q x y z i : PTm n)
    (h : Γ ⊢[PRAAx] represents f P W N q x y z)
    (hx : Γ ⊢[PRAAx] range P N q x) (hy : Γ ⊢[PRAAx] range W N q y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    ZT.toZ Γ ((block f).val i (pairT q z)) =
      Groth.ι (Q.mk Γ q)*ZT.toZ Γ ((kernel P W).val i (data q x y)) := by
  rw [block_at,kernel_at]
  let K := ZT.ofNat (inst2 P.mult i x * inst2 W.mult i y)
  refine (scaled _ _ q _ _ K (range_at P _ _ _ i hx hi) (range_at W _ _ _ i hy hi) ?_).trans ?_
  · ipra_enter [hj] with [h,hi] using [K,subst_represents]
    exact entry f P W _ _ _ _ _ _ _ h hi hj
  · change _ = _ * ZT.toZ Γ (K * _)
    rw [ZT.toZ_mul]
    ring

theorem contract (f : ZB) (P W : Profile) (N q x y z : PTm n)
    (h : Γ ⊢[PRAAx] represents f P W N q x y z)
    (hx : Γ ⊢[PRAAx] range P N q x) (hy : Γ ⊢[PRAAx] range W N q y) :
    ZT.toZ Γ (f.sum (N*q) z) =
      Groth.ι (Q.mk Γ q)*ZT.toZ Γ ((kernel P W).sum N (data q x y)) := by
  rw [blocks]
  refine (sum_scale (block f) (kernel P W) N (data q x y) (pairT q z) (ZT.ofNat q) ?_).trans ?_
  · ipra_enter [hi] with [h,hx,hy] using [subst_represents,subst_range,subst_data]
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_ofNat]
    exact block_dot f P W _ _ _ _ _ _ h hx hy hi
  · rw [ZT.toZ_ofNat]

#print axioms contract

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
