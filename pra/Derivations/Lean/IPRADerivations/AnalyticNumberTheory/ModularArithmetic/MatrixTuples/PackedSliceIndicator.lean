import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionSlice

/-! # Summing a point indicator over the companions of fixed constant coefficient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N L x y A i j z : PTm n}

variable {f : PTm 2} {g : ZB}

def pointIndicator (f : PTm 2) (g : ZB) (L x z A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ ZT.eq (g.val (var 0) (Syn.shift z))
    (ZT.ofNat (eqb (inst2 f (var 0) (Syn.shift x)) (Syn.shift A))))

ipra_subst pointIndicator [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat,subst_inst2]

theorem pointIndicator_at (e : Γ ⊢[PRAAx] pointIndicator f g L x z A)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] ZT.eq (g.val i z) (ZT.ofNat (eqb (inst2 f i x) A)) := by
  ipra_elim e at i with [hi] using [pointIndicator,ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat,subst_inst2]

theorem slice_sum_hit (h : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] pointIndicator f g L x z A)
    (hj : Γ ⊢[PRAAx] lt j L) (r : Γ ⊢[PRAAx] inst2 f j x ≐ A) :
    Γ ⊢[PRAAx] ZT.eq (g.sum L z) (ZT.ofNat one) := by
  apply ZT.derive
  refine (ZB.toZ_sum_point _ hj ?_).trans ?_
  · ipra_enter [hi,ne] with [h,e,hj,r] using
      [subst_companionSlice,subst_pointIndicator,subst_inst2,ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat]
    apply ZT.derive
    rw [ZT.toZ_eq (pointIndicator_at e hi),ZT.toZ_ofNat,ZT.toZ_ofNat,
      natEq (eqb_of_ne (slice_other h hi hj r ne))]
  rw [ZT.toZ_eq (pointIndicator_at e hj),ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (eqb_of_eq r)]

theorem slice_sum_miss (h : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] pointIndicator f g L x z A)
    (ne : Γ ⊢[PRAAx] neg (coefficient p N A ≐ y)) :
    Γ ⊢[PRAAx] ZT.eq (g.sum L z) (ZT.ofNat zero) := by
  apply ZT.derive
  refine (ZB.toZ_sum_zero_of_all _ _ _ ?_).trans (by simp)
  ipra_enter [hi] with [h,e,ne] using
    [subst_companionSlice,subst_pointIndicator,subst_coefficient,ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat]
  have u := (slice_at h hi).andE₂.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq (pointIndicator_at e hi),ZT.toZ_ofNat,ZT.toZ_ofNat]
  refine natEq (eqb_of_ne ?_)
  ipra_enter [hit] with [u,ne]
  ipra_rw [hit] at u using [subst_coefficient]
  exact ne.impE u

theorem slice_indicator_sum (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (h : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (c : Γ ⊢[PRAAx] companion p N A)
    (e : Γ ⊢[PRAAx] pointIndicator f g L x z A) :
    Γ ⊢[PRAAx] ZT.eq (g.sum L z) (ZT.ofNat (eqb (coefficient p N A) y)) := by
  ipra_cases (eq_or_ne (coefficient p N A) y) as [hit,miss] with [hp,hn,hl,h,ha,c,e]
  · have r := slice_hit hp hn hl h (.andI ha (.andI c hit))
    ipra_rw [eqb_of_eq hit] using [ZT.subst_eq,ZT.subst_ofNat]
    exact slice_sum_hit h e r.andE₁ r.andE₂
  ipra_rw [eqb_of_ne miss] using [ZT.subst_eq,ZT.subst_ofNat]
  exact slice_sum_miss h e miss

#print axioms slice_indicator_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
