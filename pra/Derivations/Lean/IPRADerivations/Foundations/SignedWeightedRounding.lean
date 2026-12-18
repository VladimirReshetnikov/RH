import IPRADerivations.Foundations.SignedFloor
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.BinderTactics

/-! # Aggregate the errors from rounding a signed sum with natural weights -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainRounding

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor subst_zfloor zfloor_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floor (a : ZT n) (D : PTm n) := zfloor a D

theorem subst_floor {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    (floor a D).subst σ = floor (a.subst σ) (Syn.subst σ D) :=
  subst_zfloor σ a D

theorem floor_bounds (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*floor a D) a ⋏
      zle a (ZT.ofNat D*(floor a D+ZT.ofNat one)) := by
  have h := zfloor_bounds a D hD
  unfold floor
  exact .andI h.andE₁ (by ipra_zle zsl h.andE₂ + sl (zero_le one))

/-- The exact signed exponent gives a lower bound for the local gain
after one unit of rounding, with both sides weighted by the same natural number. -/
theorem weighted_lower (a : ZT n) (D w : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle ((a-ZT.ofNat D)*ZT.ofNat w) (ZT.ofNat D*floor a D*ZT.ofNat w) := by
  have bound := (floor_bounds a D hD).andE₂
  ipra_zle 𝔞 w*zsl bound

#print axioms floor_bounds
#print axioms weighted_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainRounding

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open TerminalGainRounding (floor subst_floor weighted_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weighted (a : ZB) (w : PTm 2) : ZB := ⟨a.pos*w,a.neg*w⟩

def rounded (a : ZB) (d : PTm 2) : ZB :=
  let r := floor (⟨a.pos,a.neg⟩ : ZT 2) d
  ⟨r.pos,r.neg⟩

def roundedWeighted (a : ZB) (d w : PTm 2) : ZB :=
  weighted (rounded a d) (d*w)

private theorem rounded_at (a : ZB) (d : PTm 2) (i x : PTm n) :
    (rounded a d).val i x = floor (a.val i x) (inst2 d i x) := by
  change (floor (⟨a.pos,a.neg⟩ : ZT 2) d).subst ![i,x] = _
  exact subst_floor _ _ _

private theorem rounded_weighted_at (a : ZB) (d w : PTm 2) (i x : PTm n) :
    ZT.toZ Γ ((roundedWeighted a d w).val i x) =
      ZT.toZ Γ (ZT.ofNat (inst2 d i x)*floor (a.val i x) (inst2 d i x)*ZT.ofNat (inst2 w i x)) := by
  have e := congrArg (ZT.toZ Γ) (rounded_at a d i x)
  simp only [roundedWeighted,weighted,ZB.toZ_val,inst2_mul,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul] at e ⊢
  linear_combination Groth.ι (Q.mk Γ (inst2 d i x)) * Groth.ι (Q.mk Γ (inst2 w i x)) * e

private theorem adjusted_weighted_at (a : ZB) (d w : PTm 2) (i x : PTm n) :
    ZT.toZ Γ ((weighted a w+-ZB.ofNat (d*w)).val i x) =
      ZT.toZ Γ ((a.val i x-ZT.ofNat (inst2 d i x))*ZT.ofNat (inst2 w i x)) := by
  simp only [ZB.toZ_val,weighted,ZB.ofNat,HAdd.hAdd,Add.add,Neg.neg,inst2_addBody,inst2_mul,
    inst2_zero,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat]
  change Groth.ι (Q.mk Γ (inst2 a.pos i x*inst2 w i x+zero)) -
    Groth.ι (Q.mk Γ (inst2 a.neg i x*inst2 w i x+inst2 d i x*inst2 w i x)) = _
  simp only [Q.mk_add,Q.mk_mul,Q.mk_zero,map_add,map_mul,map_zero]
  ring

/-- If the total weight of the rounding charges is at most `B`,
the original signed weighted gain minus `B` is bounded by the
weighted sum of the actual integer exponents. -/
theorem net_gain_le (a : ZB) (d w : PTm 2) (N x B : PTm n)
    (positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 d (var 0) (Syn.shift x))))
    (budget : Γ ⊢[PRAAx] le (ap2 (sumF (d*w)) N x) B) :
    Γ ⊢[PRAAx] zle ((weighted a w).sum N x-ZT.ofNat B) ((roundedWeighted a d w).sum N x) := by
  let before := weighted a w+-ZB.ofNat (d*w)
  let after := roundedWeighted a d w
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      zle (before.val (var 0) (Syn.shift x)) (after.val (var 0) (Syn.shift x))) := by
    ipra_enter [small]
    have p := weighted_lower (a.val (var 0) (Syn.shift x)) (inst2 d (var 0) (Syn.shift x))
      (inst2 w (var 0) (Syn.shift x)) (positive.allOpen.wk.impE small)
    apply zle_of_comb (zsl p) ?_ (nn_zsl p)
    rw [zsl_def]
    change ZT.toZ _ ((roundedWeighted a d w).val _ _) -
      ZT.toZ _ ((weighted a w+-ZB.ofNat (d*w)).val _ _) = _
    rw [adjusted_weighted_at,rounded_weighted_at]
    rfl
  have total := ZB.sum_zle before after x N rows
  apply zle_of_comb (zsl total+sl budget) ?_ (nn_add (nn_zsl total) (nn_sl budget))
  simp only [zsl_def,sl_def,before,after,ZB.toZ_sum_add,ZB.toZ_sum_neg,ZB.toZ_sum_ofNat,ZT.toZ_sub,ZT.toZ_ofNat]
  ring

#print axioms net_gain_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold
