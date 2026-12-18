import IPRADerivations.Foundations.SignedSumScale
import IPRADerivations.Core.BinderTactics

/-! # Signed sum updates with separate parameter codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedSumDifference

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def difference (a b : ZB) : ZB := ⟨mixB a.pos b.neg, mixB a.neg b.pos⟩

theorem value (a b : ZB) (i x y : PTm n) :
    ZT.toZ Γ ((difference a b).val i (pairT x y)) =
      ZT.toZ Γ (a.val i x) - ZT.toZ Γ (b.val i y) := by
  simp only [ZB.toZ_val,difference]
  rw [natEq (mix_at _ _ _ _ _),natEq (mix_at _ _ _ _ _)]
  simp only [Q.mk_add,map_add]
  ring

theorem total (a b : ZB) (N x y : PTm n) :
    ZT.toZ Γ ((difference a b).sum N (pairT x y)) =
      ZT.toZ Γ (a.sum N x) - ZT.toZ Γ (b.sum N y) := by
  simp only [ZB.toZ_sum,difference]
  rw [natEq (sum_mix _ _ _ _ _),natEq (sum_mix _ _ _ _ _)]
  simp only [Q.mk_add,map_add]
  ring

/-- Sum a pointwise recurrence, keeping the common factor outside the sum. -/
theorem sum_step (a b c : ZB) (N x y z : PTm n) (K : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (a.val (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y) +
        (K.subst fun i => var i.succ) * c.val (var 0) (Syn.shift z)))) :
    ZT.toZ Γ (a.sum N x) = ZT.toZ Γ (b.sum N y) + ZT.toZ Γ K * ZT.toZ Γ (c.sum N z) := by
  have eq := SignedSumScale.sum_scale (Γ := Γ) (difference a b) c N z (pairT x y) K (by
    ipra_enter [hi]
    apply ZT.derive
    rw [value]
    have e := ZT.toZ_eq (h.allOpen.wk.impE hi)
    rw [ZT.toZ_add] at e
    exact sub_eq_iff_eq_add'.mpr e)
  rw [total] at eq
  exact sub_eq_iff_eq_add'.mp eq

#print axioms sum_step

end LeanProofs.IPRA.Foundations.SignedSumDifference
