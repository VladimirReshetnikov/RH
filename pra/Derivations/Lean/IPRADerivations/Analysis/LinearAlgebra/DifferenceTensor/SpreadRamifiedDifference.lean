import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.LogicTactics

/-! Adjacent differences in one cyclic fibre. The coefficients
are stored at the interior positions 1 through Z−1, with zero
at both ends. Prefix sums recover them from the image. Conversely,
every signed column of sum zero has this explicit representation. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedDifference

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_ap2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nextValue (a : ZB) : ZB := a.shifted
def diff (a : ZB) : ZB := nextValue a + -a

def primitive (a : ZB) : ZB :=
  ⟨ap2 (sumF a.pos) (var 0) (var 1),ap2 (sumF a.neg) (var 0) (var 1)⟩

def endpoints (a : ZB) (Z x : PTm n) :=
  ZT.eq (a.val zero x) (ZT.natLit 0) ⋏ ZT.eq (a.val Z x) (ZT.natLit 0)

theorem primitive_at (a : ZB) (i x : PTm n) : (primitive a).val i x = a.sum i x := by
  simp only [primitive,ZB.val,ZB.sum,inst2_ap2]
  rfl

theorem diff_at (a : ZB) (i x : PTm n) :
    ZT.toZ Γ ((diff a).val i x) = ZT.toZ Γ (a.val (succ i) x) - ZT.toZ Γ (a.val i x) :=
  ZB.toZ_val_step a i x

theorem telescope (a : ZB) (Z x : PTm n) :
    ZT.toZ Γ ((diff a).sum Z x) = ZT.toZ Γ (a.val Z x) - ZT.toZ Γ (a.val zero x) :=
  ZB.toZ_sum_step a Z x

theorem sum_zero (a : ZB) (Z x : PTm n) (ends : Γ ⊢[PRAAx] endpoints a Z x) :
    Γ ⊢[PRAAx] ZT.eq ((diff a).sum Z x) (ZT.natLit 0) := by
  apply ZT.derive
  rw [telescope,ZT.toZ_eq ends.andE₁,ZT.toZ_eq ends.andE₂]
  simp

theorem recover (a : ZB) (Z i x : PTm n) (ends : Γ ⊢[PRAAx] endpoints a Z x) :
    Γ ⊢[PRAAx] ZT.eq ((primitive (diff a)).val i x) (a.val i x) := by
  apply ZT.derive
  rw [primitive_at,telescope,ZT.toZ_eq ends.andE₁]
  simp

theorem represent (a : ZB) (Z x : PTm n) (h : Γ ⊢[PRAAx] ZT.eq (a.sum Z x) (ZT.natLit 0)) :
    let b := primitive a
    Γ ⊢[PRAAx] endpoints b Z x ⋏
      .all (lt (var 0) (Syn.shift Z) ⟶
        ZT.eq ((diff b).val (var 0) (Syn.shift x)) (a.val (var 0) (Syn.shift x))) := by
  intro b
  unfold b
  refine .andI (.andI ?_ ?_) ?_
  · rw [primitive_at]
    exact ZT.derive (by simp [ZB.toZ_sum_zero])
  · rwa [primitive_at]
  · ipra_enter [_hi]
    apply ZT.derive
    rw [diff_at,primitive_at,primitive_at,ZB.toZ_sum_succ]
    ring

#print axioms sum_zero
#print axioms recover
#print axioms represent

end LeanProofs.IPRA.Analysis.SpreadRamifiedDifference
