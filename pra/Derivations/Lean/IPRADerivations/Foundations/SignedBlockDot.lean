import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Foundations.SignedBlocks
import IPRADerivations.Foundations.SignedDotLinearity

/-! # Signed dot products in consecutive blocks

Each block can use its own parameter codes and carry a common signed
weight. The block length and number of blocks may both be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedBlocks (blocks blocks_at blocks_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dot_offset (F G : ZB) (M N X Y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((offZB (dotBody F G)).sum N (pairT M (pairT X Y)))
      (dot (offZB F) (offZB G) N (pairT M X) (pairT M Y)) := by
  apply ZT.derive
  refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT]
  apply ZT.derive
  rw [ZT.toZ_eq (offZB_val _ _ _ _), ZT.toZ_eq (dot_at _ _ _ _ _),
    ZT.toZ_eq (dot_at _ _ _ _ _), ZT.toZ_mul, ZT.toZ_mul,
    ZT.toZ_eq (offZB_val _ _ _ _), ZT.toZ_eq (offZB_val _ _ _ _)]

theorem blocks_dot (F G w b : ZB) (L N X Y z t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      ZT.eq (dot (offZB F) (offZB G) (Syn.shift N)
        (pairT (var 0 * Syn.shift N) (Syn.shift X)) (pairT (var 0 * Syn.shift N) (Syn.shift Y)))
        (w.val (var 0) (Syn.shift z) * b.val (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] ZT.eq (dot F G (L*N) X Y) (dot w b L z t) := by
  refine ZT.eq_trans (blocks_sum (dotBody F G) L N (pairT X Y)) ?_
  apply ZT.derive
  refine toZ_sum_congr _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT]
  exact ZT.eq_trans (blocks_at _ _ _ _) (ZT.eq_trans (dot_offset _ _ _ _ _ _)
    (ZT.eq_trans h.allImpOpen (ZT.eq_symm (dot_at _ _ _ _ _))))

theorem dot_block_scale (F G f g : ZB) (j N X Y x y : PTm n) (c : ZT n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (F.val (Syn.shift (j*N) + var 0) (Syn.shift X))
        ((c.subst fun i => var i.succ) * f.val (var 0) (Syn.shift x))))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (G.val (Syn.shift (j*N) + var 0) (Syn.shift Y)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (dot (offZB F) (offZB G) N (pairT (j*N) X) (pairT (j*N) Y))
      (c * dot f g N x y) := by
  refine ZT.eq_trans (dot_congr (offZB F) (offZB G) (offZB F) g N _ _ (pairT (j*N) X) y (.allImpI ?_))
    (multiple_dot _ _ _ _ _ _ _ c (.allImpI ?_))
  · simp only [shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (offZB_val G _ _ _), ZT.toZ_eq hg.allImpOpen]
  · rw [shift_pairT]
    exact ZT.eq_trans (offZB_val _ _ _ _) hf.allImpOpen

#print axioms dot_offset
#print axioms blocks_dot
#print axioms dot_block_scale

end LeanProofs.IPRA.ZB
