import IPRADerivations.DiophantineNumberTheory.QuadraticPowerSplit

/-! # Saturation of the principal test by powers of β

The returning power works whenever any power does. For an exponent l,
the exponent m + l m is at least l and has the same residue pair as m.
One m works simultaneously on the entire column. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open SignedEuclidean (zero_iff_same_remainder)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (entry test integral test_congr test_mod_multiple test_add_mul principalBit column_test
   liftQ liftZ rowArgs realArgs imagArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (T u v w : PTm n) :=
  QT.eqFm (power T v) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T u) (power T w))

ipra_subst factor [QT.eqFm,QT.mul,power,subst_powerRe,subst_powerIm,
  ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_neg,ZT.subst_ofNat]

private theorem power_factor (T u v w : PTm n) (h : Γ ⊢[PRAAx] v ≐ u+w) :
    Γ ⊢[PRAAx] factor T u v w := by
  ipra_rw [h] using [subst_factor]
  exact power_add T u w

theorem return_of_power (T K l : PTm n) (π x : QT n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T l) x) K) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] test a b π (QT.mul a b (power T (returnExponent T K)) x) K := by
  intro a b
  let m := returnExponent T K
  let j := m + l*m
  have r := return_laws T K hk
  dsimp only at r
  have s := period_multiple T K m m l hk r.andE₂.andE₂
  have d : Γ ⊢[PRAAx] integral (QT.sub (power T m) (power T j)) K :=
    .andI ((zero_iff_same_remainder hk (ZT.eq_refl _)).iffMpr s.andE₁)
      ((zero_iff_same_remainder hk (ZT.eq_refl _)).iffMpr s.andE₂)
  have big : Γ ⊢[PRAAx] le l j :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left l r.andE₁))
      (le_add_left _ _)
  have f := power_factor T l j _ (eq_add_of_le big)
  unfold factor at f
  refine (test_mod_multiple a b π _ (QT.mul a b (power T j) x) x _ K hk d ?_).iffMpr ?_
  · refine QT.derive a b ?_
    simp only [QT.toQ_sub,QT.toQ_mul]
    ring
  · refine (test_congr a b π _ _ K hk ?_).iffMpr
      (test_add_mul a b π _ _ (QT.sub (power T (monus j l)) QT.one) K hk h h)
    refine QT.derive a b ?_
    simp only [a,b,QT.toQ_eq _ _ f,QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_one]
    ring

def passes (f g : ZB) (T K N x : PTm n) (u v : ZT n) (l : PTm n) :=
  le one (principalBit (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) ⟨u,v⟩ K N (args T l x))

ipra_subst passes [principalBit,rowArgs,realArgs,imagArgs,ZB.subst_testDiv,ZB.subst_joinArgs,
  LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal.subst_args,subst_args,
  ZT.subst_add,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat]

theorem return_column (f g : ZB) (T K N x l : PTm n) (π : QT n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] passes f g T K N x π.re π.im l) :
    Γ ⊢[PRAAx] le one (powerBit f g T K N x π) := by
  have r := (column_test (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) π
    K N (args T l x) hk).iffMp h
  refine (column_test (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) π
    K N (args T (returnExponent T K) x) hk).iffMpr (.allImpI ?_)
  have y := r.allImpOpen
  have pos := (Order.shift_one_le hk).wk (ψ := lt (var 0) (Syn.shift N))
  simp only [Syn.shift,subst_args,subst_returnExponent,liftZ,ZT.subst_neg,ZT.subst_ofNat,
    one,PTm.subst_succ,PTm.subst_zero] at pos y ⊢
  refine (test_congr _ _ _ _ _ _ pos (power_entry f g _ _ _ _)).iffMpr ?_
  exact return_of_power _ _ (Syn.shift l) _ _ pos
    ((test_congr _ _ _ _ _ _ pos (power_entry f g _ _ _ _)).iffMp y)

def eventual (f g : ZB) (T K N x : PTm n) (π : QT n) :=
  Fm.ex (passes f g (Syn.shift T) (Syn.shift K) (Syn.shift N) (Syn.shift x)
    (liftZ π.re) (liftZ π.im) (var 0))

private theorem inst_lift (u : ZT n) (l : PTm n) : (liftZ u).subst (Syn.inst l) = u := by
  change (⟨Syn.subst (Syn.inst l) (Syn.shift u.pos), Syn.subst (Syn.inst l) (Syn.shift u.neg)⟩ : ZT n) = u
  simp only [Syn.subst_inst_shift]

theorem saturation (f g : ZB) (T K N x : PTm n) (π : QT n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (powerBit f g T K N x π)) (eventual f g T K N x π) := by
  refine .iffI ?_ ?_
  · ipra_enter [h]
    refine .exI (returnExponent T K) ?_
    simp only [subst_passes,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,inst_lift]
    exact h
  · ipra_enter_only [h] with [hk]
    refine .exE h ?_
    ipra_step [u] with [hk] using [powerBit,principalBit,rowArgs,realArgs,imagArgs,ZB.subst_testDiv,
      ZB.subst_joinArgs,LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal.subst_args,subst_args,
      subst_returnExponent,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat]
    exact return_column f g (Syn.shift T) _ _ _ (var 0) (liftQ π) hk u

#print axioms return_of_power
#print axioms return_column
#print axioms saturation

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
