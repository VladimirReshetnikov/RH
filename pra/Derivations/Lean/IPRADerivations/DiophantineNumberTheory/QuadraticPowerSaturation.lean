import IPRADerivations.Foundations.SignedBinders
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerSplit
import IPRADerivations.DiophantineNumberTheory.SignedRemainderRestriction

/-! # Saturation of the principal test by powers of β

The returning power works whenever any power does. For an exponent l,
the exponent m + l m is at least l and has the same residue pair as m.
One m works simultaneously on the entire column and at every positive
divisor of the modulus used to compute m. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open SignedEuclidean (remainder zero_iff_same_remainder rem_remainder_of_dvd)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (entry test integral test_congr test_mod_multiple test_mul principalBit column_test
   liftQ liftZ subst_principalBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (T u v w : PTm n) :=
  QT.eqFm (power T v) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T u) (power T w))

ipra_subst factor [QT.eqFm,QT.mul,power,subst_powerRe,subst_powerIm,
  ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_neg,ZT.subst_ofNat]

private theorem power_factor (T u v w : PTm n) (h : Γ ⊢[PRAAx] v ≐ u+w) :
    Γ ⊢[PRAAx] factor T u v w := by
  ipra_rw [h] using [subst_factor]
  exact power_add T u w

theorem return_of_power_above (T K D l : PTm n) (π x : QT n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] dvd D K)
    (h : Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T l) x) D) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] test a b π (QT.mul a b (power T (returnExponent T K)) x) D := by
  intro a b
  let m := returnExponent T K
  let j := m + l*m
  have r := return_laws T K hk
  dsimp only at r
  have s := period_multiple T K m m l hk r.andE₂.andE₂
  have d : Γ ⊢[PRAAx] integral (QT.sub (power T m) (power T j)) K :=
    .andI ((zero_iff_same_remainder hk (ZT.eq_refl _)).iffMpr s.andE₁)
      ((zero_iff_same_remainder hk (ZT.eq_refl _)).iffMpr s.andE₂)
  have restrict (u : ZT n) (hu : Γ ⊢[PRAAx] remainder u K ≐ zero) :
      Γ ⊢[PRAAx] remainder u D ≐ zero :=
    (rem_remainder_of_dvd u hk hd hv).eqSymm.eqTrans ((rem_of_eq hu).eqTrans (rem_zero D))
  have d' : Γ ⊢[PRAAx] integral (QT.sub (power T m) (power T j)) D :=
    .andI (restrict _ d.andE₁) (restrict _ d.andE₂)
  have big : Γ ⊢[PRAAx] le l j :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left l r.andE₁))
      (le_add_left _ _)
  have f := power_factor T l j _ (eq_add_of_le big)
  unfold factor at f
  refine (test_mod_multiple a b π _ (QT.mul a b (power T j) x) x _ D hd d' ?_).iffMpr ?_
  · refine QT.derive a b ?_
    simp only [QT.toQ_sub,QT.toQ_mul]
    ring
  · refine (test_congr a b π _ _ D hd ?_).iffMpr
      (test_mul a b π (power T (monus j l)) _ D hd h)
    refine QT.derive a b ?_
    simp only [a,b,QT.toQ_eq _ _ f,QT.toQ_mul]
    ring

theorem return_of_power (T K l : PTm n) (π x : QT n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T l) x) K) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] test a b π (QT.mul a b (power T (returnExponent T K)) x) K :=
  return_of_power_above T K K l π x hk hk (dvd_refl K) h

def passes (f g : ZB) (T K N x : PTm n) (u v : ZT n) (l : PTm n) :=
  le one (principalBit (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) ⟨u,v⟩ K N (args T l x))

ipra_subst passes [subst_principalBit,subst_args,ZT.subst_neg,ZT.subst_ofNat]

theorem return_column_above (f g : ZB) (T K D N x l : PTm n) (π : QT n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] dvd D K)
    (h : Γ ⊢[PRAAx] passes f g T D N x π.re π.im l) :
    Γ ⊢[PRAAx] passes f g T D N x π.re π.im (returnExponent T K) := by
  have r := (column_test (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) π
    D N (args T l x) hd).iffMp h
  refine (column_test (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) π
    D N (args T (returnExponent T K) x) hd).iffMpr (.allImpI ?_)
  have y := r.allImpOpen
  have pos := (Order.shift_one_le hd).wk (ψ := lt (var 0) (Syn.shift N))
  simp only [Syn.shift,subst_args,subst_returnExponent,liftZ,ZT.subst_neg,ZT.subst_ofNat,
    one,PTm.subst_succ,PTm.subst_zero] at pos y ⊢
  refine (test_congr _ _ _ _ _ _ pos (power_entry f g _ _ _ _)).iffMpr ?_
  exact return_of_power_above _ _ _ (Syn.shift l) _ _ (Order.shift_one_le hk).wk pos
    (Gcd.shift_dvd hv).wk
    ((test_congr _ _ _ _ _ _ pos (power_entry f g _ _ _ _)).iffMp y)

theorem return_column (f g : ZB) (T K N x l : PTm n) (π : QT n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] passes f g T K N x π.re π.im l) :
    Γ ⊢[PRAAx] le one (powerBit f g T K N x π) :=
  return_column_above f g T K K N x l π hk hk (dvd_refl K) h

def eventual (f g : ZB) (T K N x : PTm n) (π : QT n) :=
  Fm.ex (passes f g (Syn.shift T) (Syn.shift K) (Syn.shift N) (Syn.shift x)
    (liftZ π.re) (liftZ π.im) (var 0))

theorem saturation (f g : ZB) (T K N x : PTm n) (π : QT n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (powerBit f g T K N x π)) (eventual f g T K N x π) := by
  refine .iffI ?_ ?_
  · ipra_enter [h]
    refine .exI (returnExponent T K) ?_
    simp only [subst_passes,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,liftZ,ZT.subst_inst_shift]
    exact h
  · ipra_enter_only [h] with [hk]
    refine .exE h ?_
    ipra_step [u] with [hk] using [powerBit,subst_principalBit,subst_args,
      subst_returnExponent,ZT.subst_neg,ZT.subst_ofNat]
    exact return_column f g (Syn.shift T) _ _ _ (var 0) (liftQ π) hk u

#print axioms return_of_power_above
#print axioms return_of_power
#print axioms return_column_above
#print axioms return_column
#print axioms saturation

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
