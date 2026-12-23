import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStack
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain

/-! # Reducing a stack of rectangular matrices block by block -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p d r m j A B : PTm n} {f g : PTm 2}

theorem changeBase_block (m A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one Q)
    (hj : Γ ⊢[PRAAx] lt j r) (d : PTm n) :
    Γ ⊢[PRAAx] rowBlock p d r m (changeBase Q p (d*r) m A) j ≐
      changeBase Q p d m (rowBlock Q d r m A j) := by
  refine ext hp (rowBlock_lt _ _ _ _ _ hp) (changeBase_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hl,hi] with [hp,hq,hj] using [subst_rowBlock,subst_changeBase,subst_entry]
  exact (rowBlock_entry _ hp hj hi hl).eqTrans
    ((changeBase_at _ _ hp (block_lt hj hi) hl).eqTrans
      ((rem_of_eq (rowBlock_entry _ hq hj hi hl).eqSymm).eqTrans
        (changeBase_at _ _ hp hi hl).eqSymm))

theorem stack_block_projection (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j r)
    (high : Γ ⊢[PRAAx] lt (inst2 f j A) (size Q d m))
    (e : Γ ⊢[PRAAx] changeBase Q p d m (inst2 f j A) ≐ inst2 g j B) :
    Γ ⊢[PRAAx] rowBlock p d r m (changeBase Q p (d*r) m (stack f Q d r m A)) j ≐
      rowBlock p d r m (stack g p d r m B) j := by
  have low := lt_congr e (.eqRefl _) (changeBase_lt _ _ _ _ hp)
  exact (changeBase_block m _ hp hq hj d).eqTrans
    ((changeBase_eq _ _ _ _ (rowBlock_stack hq hd hj high)).eqTrans
      (e.eqTrans (rowBlock_stack hp hd hj low).eqSymm))

theorem changeBase_stack (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (inst2 f (var 0) (Syn.shift A)) (size (Syn.shift Q) (Syn.shift d) (Syn.shift m)) ⋏
      changeBase (Syn.shift Q) (Syn.shift p) (Syn.shift d) (Syn.shift m)
        (inst2 f (var 0) (Syn.shift A)) ≐ inst2 g (var 0) (Syn.shift B))) :
    Γ ⊢[PRAAx] changeBase Q p (d*r) m (stack f Q d r m A) ≐ stack g p d r m B := by
  refine ext_blocks hp hd (changeBase_lt _ _ _ _ hp) (stack_lt _ _ _ _ _ hp) ?_
  unfold agreeBlocks
  ipra_enter [hj] with [hp,hq,hd] using [subst_rowBlock,subst_stack,subst_changeBase]
  have w := e.allOpen.wk.impE hj
  exact stack_block_projection hp hq hd hj w.andE₁ w.andE₂

#print axioms changeBase_block
#print axioms stack_block_projection
#print axioms changeBase_stack

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
