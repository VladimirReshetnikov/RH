import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Foundations.GcdSubstitution

/-! # A signed Bézout step with a positive first entry

The columns (u, v) and (−db, da) have determinant one and carry
the row (a, b) to (g, 0). The same formulas cover b = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.SignedBezout

open_ipra
open GapDecision (zabs subst_zabs)
open GcdSubstitution (subst_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Choose +1 for equality and −1 otherwise. -/
private def orient (x y : PTm n) : ZT n := ⟨eqb x y,monus one (eqb x y)⟩

private theorem orient_eq {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    ZT.toZ Γ (orient x y) = 1 := by
  have e := eqb_of_eq h
  have m := (congrMonus (.eqRefl one) e).eqTrans (monus_self one)
  simp only [orient,ZT.toZ,Q.sound e,Q.sound m,Q.mk_one,Q.mk_zero,map_one,map_zero,sub_zero]

private theorem orient_ne {x y : PTm n} (h : Γ ⊢[PRAAx] neg (x ≐ y)) :
    ZT.toZ Γ (orient x y) = -1 := by
  have e := eqb_of_ne h
  have m := (congrMonus (.eqRefl one) e).eqTrans (monus_zero one)
  simp only [orient,ZT.toZ,Q.sound e,Q.sound m,Q.mk_one,Q.mk_zero,map_one,map_zero,zero_sub]

/-- The choice +1 at zero keeps the sign invertible. -/
def sign (b : ZT n) := orient (monus b.neg b.pos) zero

theorem sign_sq (b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (sign b * sign b) (ZT.ofNat one) := by
  unfold sign
  ipra_rcases eq_or_ne (monus b.neg b.pos) zero as e | e
  · apply ZT.derive
    rw [ZT.toZ_mul,orient_eq e,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul]
  · apply ZT.derive
    rw [ZT.toZ_mul,orient_ne e,ZT.toZ_ofNat,Q.mk_one,map_one,neg_mul_neg,_root_.one_mul]

theorem signed_abs (b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (sign b * ZT.ofNat (zabs b)) b := by
  unfold sign
  ipra_rcases eq_or_ne (monus b.neg b.pos) zero as e | e
  · have h := eq_add_of_le e
    apply ZT.derive
    rw [ZT.toZ_mul,orient_eq e,ZT.toZ_ofNat]
    simp only [zabs,Probability.Variance.ad,ZT.toZ,Q.mk_add,Q.sound e,Q.mk_zero,map_zero,map_add,
      Q.sound h]
    ring
  · have h : _ ⊢[PRAAx] le b.pos b.neg :=
      .orE (le_total b.pos b.neg) Prf.hyp0 (.botE _ (e.wk.impE Prf.hyp0))
    have t := eq_add_of_le h
    apply ZT.derive
    rw [ZT.toZ_mul,orient_ne e,ZT.toZ_ofNat]
    simp only [zabs,Probability.Variance.ad,ZT.toZ,Q.mk_add,Q.sound h,Q.mk_zero,map_zero,map_add,
      Q.sound t]
    ring

private abbrev s (a d : PTm n) := Bezout.cur one zero (succ d) a d
private abbrev t (a d : PTm n) := Bezout.cur zero one (succ d) a d

/-- Select which of the two identities from `bezout_at` gives the gcd. -/
private def dir (a d : PTm n) := orient (gcd a d + t a d*d) (s a d*a)
private def left (a d : PTm n) := dir a d * ZT.ofNat (s a d)
private def right (a d : PTm n) := -(dir a d * ZT.ofNat (t a d))

private theorem natural_combination (a d : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * left a d + ZT.ofNat d * right a d) (ZT.ofNat (gcd a d)) := by
  unfold left right dir
  ipra_rcases eq_or_ne (gcd a d + t a d*d) (s a d*a) as e | e
  · have h := congrArg Groth.ι (Q.sound e)
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat,orient_eq e,Q.mk_add,Q.mk_mul,
      map_add,map_mul] at h ⊢
    linear_combination -h
  · have eq : _ ⊢[PRAAx] gcd a d + s a d*a ≐ t a d*d :=
      .orE (bezout_at a d) (.botE _ (e.wk.impE Prf.hyp0)) Prf.hyp0
    have h := congrArg Groth.ι (Q.sound eq)
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat,orient_ne e,Q.mk_add,Q.mk_mul,
      map_add,map_mul] at h ⊢
    linear_combination -h


def g (a : PTm n) (b : ZT n) := gcd a (zabs b)
def da (a : PTm n) (b : ZT n) := ZT.ofNat (quo a (g a b))
def db (a : PTm n) (b : ZT n) := sign b * ZT.ofNat (quo (zabs b) (g a b))
def u (a : PTm n) (b : ZT n) := left a (zabs b)
def v (a : PTm n) (b : ZT n) := sign b * right a (zabs b)

theorem g_positive (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (g a b) :=
  Common.one_le_of_pos (ChineseRemainder.gcd_pos (Common.pos_of_one_le ha))

private theorem factor {G x : PTm n} (hg : Γ ⊢[PRAAx] G ≐ succ (pred G))
    (h : Γ ⊢[PRAAx] dvd G x) : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G * ZT.ofNat (quo x G)) (ZT.ofNat x) := by
  have eq := (div_mod_at hg).andE₁.eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.sound eq,Q.mk_mul,map_mul]

theorem mul_da (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (g a b) * da a b) (ZT.ofNat a) := by
  have hg := Common.pos_of_one_le (g_positive a b ha)
  exact factor hg (gcd_dvd_at hg).andE₁

theorem mul_db (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (g a b) * db a b) b := by
  have hg := Common.pos_of_one_le (g_positive a b ha)
  have eq := ZT.toZ_eq (factor hg (gcd_dvd_at hg).andE₂)
  apply ZT.derive
  rw [db,ZT.toZ_mul,ZT.toZ_mul,_root_.mul_left_comm,← ZT.toZ_mul,eq,← ZT.toZ_mul]
  exact ZT.toZ_eq (signed_abs b)

theorem combination (a : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * u a b + b * v a b) (ZT.ofNat (g a b)) := by
  have sq := ZT.toZ_eq (sign_sq (Γ := Γ) b)
  have recov := ZT.toZ_eq (signed_abs (Γ := Γ) b)
  have base := ZT.toZ_eq (natural_combination (Γ := Γ) a (zabs b))
  rw [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one] at sq
  apply ZT.derive
  rw [g,← base,ZT.toZ_add,ZT.toZ_add,u,v,ZT.toZ_mul b,← recov]
  simp only [ZT.toZ_mul]
  linear_combination ZT.toZ Γ (ZT.ofNat (zabs b)) * ZT.toZ Γ (right a (zabs b)) * sq

private theorem cancel {G : PTm n} {x y : ZT n} (hg : Γ ⊢[PRAAx] le one G)
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G * x) (ZT.ofNat G * y)) :
    Γ ⊢[PRAAx] ZT.eq x y := by
  apply Common.mul_cancel_eq (Common.pos_of_one_le hg)
  change Γ ⊢[PRAAx] G*x.pos+zero*x.neg+(G*y.neg+zero*y.pos) ≐
    G*y.pos+zero*y.neg+(G*x.neg+zero*x.pos) at eq
  exact (by ipra_ring : Γ ⊢[PRAAx] G * (x.pos+y.neg) ≐
    G*x.pos+zero*x.neg+(G*y.neg+zero*y.pos)).eqTrans (eq.eqTrans (by ipra_ring))

theorem bezout (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] ZT.eq (da a b * u a b + db a b * v a b) (ZT.ofNat one) := by
  apply cancel (g_positive a b ha)
  apply ZT.derive
  have h₁ := ZT.toZ_eq (mul_da a b ha)
  have h₂ := ZT.toZ_eq (mul_db a b ha)
  have h₃ := ZT.toZ_eq (combination (Γ := Γ) a b)
  rw [ZT.toZ_mul (ZT.ofNat (g a b)) (ZT.ofNat one),ZT.toZ_ofNat one,Q.mk_one,map_one]
  simp only [ZT.toZ_mul,ZT.toZ_add] at h₁ h₂ h₃ ⊢
  linear_combination ZT.toZ Γ (u a b) * h₁ + ZT.toZ Γ (v a b) * h₂ + h₃

theorem spec (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (g a b) ⋏ ZT.eq (ZT.ofNat (g a b) * da a b) (ZT.ofNat a) ⋏
      ZT.eq (ZT.ofNat (g a b) * db a b) b ⋏
      ZT.eq (da a b * u a b + db a b * v a b) (ZT.ofNat one) :=
  .andI (g_positive a b ha) (.andI (mul_da a b ha) (.andI (mul_db a b ha) (bezout a b ha)))

section Substitution

variable {m : ℕ} (σ : Fin n → PTm m)

private theorem subst_orient (x y : PTm n) :
    ZT.subst σ (orient x y) = orient (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [orient,ZT.subst,subst_eqb,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem subst_sign (b : ZT n) : ZT.subst σ (sign b) = sign (ZT.subst σ b) := by
  simp only [sign,subst_orient,PTm.subst_monus,PTm.subst_zero]
  rfl

private theorem subst_dir (a d : PTm n) :
    ZT.subst σ (dir a d) = dir (Syn.subst σ a) (Syn.subst σ d) := by
  simp only [dir,subst_orient,s,t,PTm.subst_add,PTm.subst_mul,subst_gcd,
    Bezout.subst_cur,PTm.subst_succ]

theorem subst_g (a : PTm n) (b : ZT n) :
    Syn.subst σ (g a b) = g (Syn.subst σ a) (ZT.subst σ b) := by
  simp only [g,subst_gcd,subst_zabs]

theorem subst_da (a : PTm n) (b : ZT n) :
    ZT.subst σ (da a b) = da (Syn.subst σ a) (ZT.subst σ b) := by
  simp only [da,ZT.subst_ofNat,subst_ap2,subst_g]

theorem subst_db (a : PTm n) (b : ZT n) :
    ZT.subst σ (db a b) = db (Syn.subst σ a) (ZT.subst σ b) := by
  simp only [db,ZT.subst_mul,subst_sign,ZT.subst_ofNat,subst_ap2,subst_g,subst_zabs]

theorem subst_u (a : PTm n) (b : ZT n) :
    ZT.subst σ (u a b) = u (Syn.subst σ a) (ZT.subst σ b) := by
  simp only [u,left,ZT.subst_mul,subst_dir,ZT.subst_ofNat,s,Bezout.subst_cur,PTm.subst_succ,subst_zabs]

theorem subst_v (a : PTm n) (b : ZT n) :
    ZT.subst σ (v a b) = v (Syn.subst σ a) (ZT.subst σ b) := by
  simp only [v,right,ZT.subst_mul,subst_sign,ZT.subst_neg,subst_dir,ZT.subst_ofNat,t,
    Bezout.subst_cur,PTm.subst_succ,subst_zabs]

end Substitution

#print axioms spec

end LeanProofs.IPRA.Foundations.SignedBezout
