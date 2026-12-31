import IPRADerivations.Foundations.SignedBlocks
import IPRADerivations.Foundations.SignedDotUnit

/-! # A signed sum supported on a single block

The weights depend only on the block number. Factoring the inner
sum out leaves a unit vector, including when the block width is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedBlocks (blocks blocks_at blocks_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_unit (L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] ZT.eq (unitVector.sum L u) (ZT.ofNat one) := by
  apply ZT.derive
  refine (toZ_sum_point unitVector (x := u) hu ?_).trans ?_
  · ipra_enter [_hi,hne]
    rw [unitVector_at]
    exact ZT.ofNat_congr (eqb_of_ne hne)
  · rw [unitVector_at]
    exact ZT.toZ_eq (ZT.ofNat_congr (eqb_of_eq (.eqRefl u)))

theorem sum_block (f g : ZB) (L R u x y : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        ZT.eq (f.val (var 1*Syn.shift (Syn.shift R)+var 0) (Syn.shift (Syn.shift x)))
          (ZT.ofNat (eqb (var 1) (Syn.shift (Syn.shift u))) * g.val (var 0) (Syn.shift (Syn.shift y)))))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (L*R) x) (g.sum R y) := by
  apply ZT.derive
  rw [ZT.toZ_eq (blocks_sum _ _ _ _)]
  refine (toZ_sum_scale _ unitVector (g.sum R y) L _ u ?_).trans ?_
  · refine .allImpI ?_
    rw [shift_pairT,unitVector_at,ZB.subst_sum]
    apply ZT.derive
    rw [ZT.toZ_eq (blocks_at _ _ _ _),ZT.toZ_mul,_root_.mul_comm]
    refine toZ_sum_scale _ _ _ _ _ _ (.allImpI ?_)
    simp only [Syn.shift,subst_pairT,PTm.subst_mul,ZT.subst_ofNat,subst_eqb,Syn.subst_var]
    exact ZT.eq_trans (offZB_val _ _ _ _) h.allImpOpen.allImpOpen
  · rw [ZT.toZ_eq (sum_unit _ _ hu)]
    simp

#print axioms sum_unit
#print axioms sum_block

end LeanProofs.IPRA.ZB
