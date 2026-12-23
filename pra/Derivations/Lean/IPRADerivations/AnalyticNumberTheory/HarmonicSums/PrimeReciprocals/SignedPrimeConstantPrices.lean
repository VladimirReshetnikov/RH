import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantSums
import IPRADerivations.Foundations.SignedFloor

/-! # A constant signed price with zero finite fees

The real price may be negative. Rounding the scaled target down gives
a price that satisfies every row test, including for negative targets. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds)
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (matrix)

variable {n : ℕ} {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm n)}

def signedFamily (a : ZT 1) : Family :=
  ⟨⟨Syn.shift a.pos,Syn.shift a.neg⟩,ZB.ofNat zero,one⟩

private theorem signed_at (a : ZT 1) :
    (signedFamily a).arch.val (var 0) (var 1) = a.subst (fun i => var i.succ) :=
  congrArg₂ ZT.mk (inst2_vars (Syn.shift a.pos)) (inst2_vars (Syn.shift a.neg))

theorem signed_arch (a : ZT 1) (m : PTm 1) :
    ZT.toZ Γ ((signedFamily a).archSum m) = ZT.toZ Γ (ZT.ofNat m*a) := by
  rw [Family.archSum,ZT.toZ_mul]
  refine constant_sum (K := a) ?_
  ipra_enter [_hi]
  change _ ⊢[PRAAx] ZT.eq ((signedFamily a).arch.val (var 0) (var 1)) _
  rw [signed_at]
  exact ZT.derive rfl

theorem signed_fees (a : ZT 1) (m : PTm 1) (p x : PTm n) :
    ZT.toZ Δ (((signedFamily a).feeSum m).val p x) = 0 :=
  constant_fees zero zero m p x

theorem signed_total (s : Scale) (a : ZT 1) (m : PTm 1) :
    ZT.toZ Γ (total s ((signedFamily a).feeSum m)) = 0 := by
  rw [total,ZB.toZ_sum]
  exact sub_self _

theorem signed_each (s : Scale) (m : PTm 1) (a H : ZT 1)
    (ha : Γ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F)*a) (ZT.ofNat s.K*H)) :
    Γ ⊢[PRAAx] (signedFamily a).each s m H := by
  dsimp only [Family.each,factors]
  rw [signed_at]
  ipra_enter [_hi] with [ha] using [ZT.subst_zle,ZT.subst_mul,ZT.subst_ofNat]
  ipra_zle [signedFamily,matrix,ZB3.rowBody,ZB.ofNat,ZB.toZ_sum,sub_self,
    Syn.shift,PTm.subst_mul,ZT.subst_ofNat,ZT.subst_mul] 𝔞 (Syn.shift s.c)*zsl ha

theorem signed_floor_each (s : Scale) (m : PTm 1) (H : ZT 1)
    (hT : Γ ⊢[PRAAx] le one (s.U*s.F)) :
    Γ ⊢[PRAAx] (signedFamily (zfloor (ZT.ofNat s.K*H) (s.U*s.F))).each s m H :=
  signed_each s m _ H (zfloor_bounds (ZT.ofNat s.K*H) (s.U*s.F) hT).andE₁

#print axioms signed_arch
#print axioms signed_fees
#print axioms signed_total
#print axioms signed_each
#print axioms signed_floor_each

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
