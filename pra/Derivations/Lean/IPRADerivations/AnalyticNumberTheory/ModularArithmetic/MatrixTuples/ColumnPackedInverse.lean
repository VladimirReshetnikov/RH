import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCopies

/-! # Passing a packed left inverse to the tuple permutation test -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (vanishes subst_vanishes kernel_image belongs permute_all regular regularAt subst_regularAt)
open PackedRectangle (mul subst_mul unit subst_unit left_restore mul_eq copies_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d r A B u : PTm n}

theorem packed_kernel (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] mul p N N N B A ≐ unit p N)
    (hu : Γ ⊢[PRAAx] lt u (pw p N))
    (hz : Γ ⊢[PRAAx] vanishes p N (matrix p N A) zero u ≐ one) :
    Γ ⊢[PRAAx] u ≐ zero := by
  have a := (packed_act N A u hp).eqSymm.eqTrans
    ((kernel_image _ _ _ _ _ hp hz).eqTrans (packed_act _ _ _ hp))
  have b : Γ ⊢[PRAAx] lt u (PackedRectangle.size p N one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hu
  exact (left_restore hp h b).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) a).eqTrans
      (left_restore hp h (PackedRectangle.zero_lt _ _ (le_trans Common.one_le_two hp))))

theorem packed_belongs (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] mul p N N N B A ≐ unit p N) :
    Γ ⊢[PRAAx] belongs p N one (matrix p N A) := by
  refine .andI (matrix_lt _ hp hn) (permute_all _ _ _ _ hp ?_)
  unfold regular
  ipra_enter [hl] with [hp,h] using [subst_regularAt,subst_matrix,subst_mul,subst_unit]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_regularAt]
  unfold regularAt
  ipra_enter [hu,hz] with [hp,h] using [subst_vanishes,subst_matrix,subst_mul,subst_unit]
  exact packed_kernel hp h hu hz

theorem copies_belong (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r) (h : Γ ⊢[PRAAx] mul p d d d B A ≐ unit p d) :
    Γ ⊢[PRAAx] belongs p (d*r) one (copiesMatrix p d r A) :=
  packed_belongs hp (Common.one_le_mul _ _ hd hr) (copies_inverse r hp hd h)

#print axioms packed_belongs
#print axioms copies_belong

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
