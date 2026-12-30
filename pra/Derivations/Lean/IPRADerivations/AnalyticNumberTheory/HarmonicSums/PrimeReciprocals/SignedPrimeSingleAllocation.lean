import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.Core.WeightedDeltaSum

/-! # Allocating a signed height at one index

At a positive weight choose the largest integer coefficient whose
scaled contribution fits the given height. The unused part is the
Euclidean remainder. Keeping it explicit permits a single combined
test for two heights even when the second row has negative entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zrem zfloor_div_mod)
open LeanProofs.IPRA.WeightedFubini (weighted_delta)
open GRH.TerminalGainFold (weighted)

variable {Γ : List (Fm PTm 1)} (s : Scale) (i : PTm 1)

def singleEntry (a : ZT 1) : ZB :=
  let b := eqb (var 0) (Syn.shift i)
  ⟨b*Syn.shift a.pos,b*Syn.shift a.neg⟩

theorem single_entry_total (a : ZT 1) (hi : Γ ⊢[PRAAx] lt i s.N) :
    Γ ⊢[PRAAx] ZT.eq (total s (singleEntry i a)) (ZT.ofNat (inst2 s.w i (var 0))*a) := by
  apply ZT.derive
  simp only [total,singleEntry,weighted,ZB.toZ_sum,ZT.toZ_mul,ZT.toZ_ofNat]
  rw [natEq (weighted_delta s.w a.pos hi),natEq (weighted_delta s.w a.neg hi)]
  simp only [ZT.toZ,Q.mk_mul,map_mul]
  ring

def singleAllocation (H : ZT 1) : ZB :=
  singleEntry i (zfloor (ZT.ofNat s.c*H) (s.U*inst2 s.w i (var 0)))

def singleRemainder (H : ZT 1) :=
  zrem (ZT.ofNat s.c*H) (s.U*inst2 s.w i (var 0))

theorem single_allocation_exact (H : ZT 1) (hi : Γ ⊢[PRAAx] lt i s.N)
    (hd : Γ ⊢[PRAAx] le one (s.U*inst2 s.w i (var 0))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat s.c*H)
      (ZT.ofNat s.U*total s (singleAllocation s i H) + ZT.ofNat (singleRemainder s i H)) ⋏
      lt (singleRemainder s i H) (s.U*inst2 s.w i (var 0)) := by
  have dm := zfloor_div_mod (ZT.ofNat s.c*H) _ hd
  have eq := single_entry_total s i (zfloor (ZT.ofNat s.c*H) (s.U*inst2 s.w i (var 0))) hi
  refine .andI ?_ dm.andE₂
  ipra_lc [singleAllocation,singleRemainder] ZT.toZ_eq dm.andE₁ - 𝔞 s.U*ZT.toZ_eq eq

theorem single_allocation_bounds (H : ZT 1) (hi : Γ ⊢[PRAAx] lt i s.N)
    (hd : Γ ⊢[PRAAx] le one (s.U*inst2 s.w i (var 0))) :
    let T := ZT.ofNat s.U*total s (singleAllocation s i H)
    Γ ⊢[PRAAx] zle T (ZT.ofNat s.c*H) ⋏
      zle (ZT.ofNat s.c*H + ZT.ofNat one) (T + ZT.ofNat (s.U*inst2 s.w i (var 0))) := by
  intro T
  have dm := single_allocation_exact s i H hi hd
  refine .andI ?_ ?_
  · ipra_zle [T] sl (zero_le (singleRemainder s i H)) with ZT.toZ_eq dm.andE₁
  · ipra_zle [T] sl dm.andE₂ with -ZT.toZ_eq dm.andE₁

theorem single_allocation_split (u : PTm 1) (H J : ZT 1) (V : ZB)
    (hi : Γ ⊢[PRAAx] lt i s.N) (hd : Γ ⊢[PRAAx] le one (s.U*inst2 s.w i (var 0)))
    (h : Γ ⊢[PRAAx] zle
      (ZT.ofNat s.U*total s (combine V (singleAllocation s i H) u) + ZT.ofNat (u*singleRemainder s i H))
      (ZT.ofNat s.c*(J + ZT.ofNat u*H))) :
    Γ ⊢[PRAAx] bound s (ZT.ofNat zero) (singleAllocation s i H) H ⋏
      bound s (ZT.ofNat zero) V J := by
  have exactSum := single_allocation_exact s i H hi hd
  have both := total_combine (Γ := Γ) s V (singleAllocation s i H) u
  unfold bound
  refine .andI ?_ ?_
  · ipra_zle 𝔞 s.K*zsl (single_allocation_bounds s i H hi hd).andE₁
  · ipra_zle 𝔞 s.K*zsl h with 𝔞 (s.K*s.U)*ZT.toZ_eq both - 𝔞 (s.K*u)*ZT.toZ_eq exactSum.andE₁

#print axioms single_entry_total
#print axioms single_allocation_exact
#print axioms single_allocation_bounds
#print axioms single_allocation_split

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
