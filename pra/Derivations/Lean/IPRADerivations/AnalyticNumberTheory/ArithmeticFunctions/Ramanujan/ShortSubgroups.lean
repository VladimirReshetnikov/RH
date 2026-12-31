import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicProjector
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.OrderTactics

/-! # Ramanujan sums on two- and three-element subgroups

In the convolution with the subgroup indicator, each block of F
consecutive indices starting at a multiple of F contributes exactly
its first term. Starting the convolution at the last requested
exponent lists the desired translates in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open ShiftedDivisors (modSub rem_add_modSub rem_cancel_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def masked := signedDot (ZB.ofNat mulMask) (shiftRevZB samples)
private def args (P F c : PTm n) := pairT F (pairT (pairT P c) P)

ipra_subst args [subst_pairT]

private theorem masked_at (P F c u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (masked.val u (args P F c))
      (ZT.ofNat (eqb (rem u F) zero) * signed P (modSub P c u)) := by
  have h := cyclicConv_term (Γ := Γ) (ZB.ofNat mulMask) samples P c F P u
  rw [samples_at] at h
  have e : (ZB.ofNat mulMask).val u F = ZT.ofNat (eqb (rem u F) zero) := by
    simp only [ZB.ofNat,ZB.val,mulMask_at,ZT.ofNat]
    rw [show inst2 (zero : PTm 2) u F = zero by simp [inst2]]
  rw [e] at h
  exact h

private theorem shifted (P b x c : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] c ≐ b+x) :
    Γ ⊢[PRAAx] ZT.eq (signed P (modSub P c b)) (signed P x) := by
  have pos := Common.pos_of_one_le hp
  have r := rem_cancel_left pos ((rem_add_modSub pos c b).eqTrans (rem_of_eq hc))
  apply ZT.derive
  rw [← ZT.toZ_eq (signed_mod hp (modSub P c b)),← ZT.toZ_eq (signed_mod hp x),
    ← samples_at,← samples_at,ZB.toZ_val_congr samples r (.eqRefl P)]

private theorem extend (P F c b x : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hf : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] dvd F b)
    (hc : Γ ⊢[PRAAx] c ≐ b+x) :
    ZT.toZ Γ (masked.sum (b+F) (args P F c)) =
      ZT.toZ Γ (masked.sum b (args P F c)) + ZT.toZ Γ (signed P x) := by
  rw [ZB.toZ_sum_split, ZB.toZ_sum_point _ (j := zero) hf]
  · rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _),ZB.toZ_val_congr masked (add_zero b) (.eqRefl _),
      ZT.toZ_eq (masked_at _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (shifted _ _ _ _ hp hc),
      ZT.toZ_ofNat,natEq (eqb_of_eq hb)]
    simp
  · ipra_enter [hi,ne] with [hf,hb] using [subst_args,ZB.subst_val,dvd,rem,subst_ap2]
    ipra_scope i sh Δ
    have r := (rem_of_eq (add_comm (sh b) i)).eqTrans
      ((rem_add_of_dvd i hb).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le hf) hi).andE₂)
    have z := eqb_of_ne (show Δ ⊢[PRAAx] neg (rem (sh b+i) (sh F) ≐ zero) from
      .impI (ne.wk.impE (r.wk.eqSymm.eqTrans Prf.hyp0)))
    dsimp only [Δ,sh,i,Syn.shift] at z
    apply ZT.derive
    rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _),ZT.toZ_eq (masked_at _ _ _ _),
      ZT.toZ_mul,ZT.toZ_ofNat,natEq z]
    simp

theorem half_turn (P F c : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] P ≐ two*F) :
    Γ ⊢[PRAAx] ZT.eq (signed P c + signed P (c+F)) (ZT.ofNat zero) := by
  have hf := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) e hp)
  have h := ZT.toZ_eq (subgroup_annihilate (Common.pos_of_one_le hp) e (le_refl _) (c+F))
  have d := dvd_add_all (rem_zero (Γ := Γ) F) (dvd_refl F)
  have span : Γ ⊢[PRAAx] P ≐ zero+F+F := e.eqTrans (by ipra_ring)
  change ZT.toZ Γ (masked.sum P (args P F (c+F))) = _ at h
  rw [ZB.toZ_sum_bound_congr _ span,
    extend P F (c+F) _ c hp hf d (by ipra_ring),
    extend P F (c+F) _ (c+F) hp hf (rem_zero F) (by ipra_ring),ZB.toZ_sum_zero] at h
  apply ZT.derive
  rw [ZT.toZ_add,← h]
  ring

theorem third_turn (P F c : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] P ≐ (two+one)*F) :
    Γ ⊢[PRAAx] ZT.eq (signed P c + signed P (c+F) + signed P (c+F+F)) (ZT.ofNat zero) := by
  have hf := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) e hp)
  have h := ZT.toZ_eq (subgroup_annihilate (Common.pos_of_one_le hp) e (le_add_right _ _) (c+F+F))
  have d := dvd_add_all (rem_zero (Γ := Γ) F) (dvd_refl F)
  have span : Γ ⊢[PRAAx] P ≐ zero+F+F+F := e.eqTrans (by ipra_ring)
  change ZT.toZ Γ (masked.sum P (args P F (c+F+F))) = _ at h
  rw [ZB.toZ_sum_bound_congr _ span,
    extend P F (c+F+F) _ c hp hf (dvd_add_all d (dvd_refl F)) (by ipra_ring),
    extend P F (c+F+F) _ (c+F) hp hf d (by ipra_ring),
    extend P F (c+F+F) _ (c+F+F) hp hf (rem_zero F) (by ipra_ring),ZB.toZ_sum_zero] at h
  apply ZT.derive
  rw [ZT.toZ_add,ZT.toZ_add,← h]
  ring

#print axioms half_turn
#print axioms third_turn

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
