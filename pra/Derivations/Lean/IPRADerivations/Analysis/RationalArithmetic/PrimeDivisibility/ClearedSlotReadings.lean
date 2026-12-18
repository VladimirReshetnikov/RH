import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedNormProducts
import IPRADerivations.Foundations.SignedFloor
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Computing cleared slot valuations

The slot program reads a prime and a parameter, then takes the
signed quotient of the scaled norm valuation by the relative degree.
Exactness can be checked slot by slot. A common multiplier divisible
by the degree discharges all remainder tests at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zrem subst_zfloor subst_zrem
  zfloor_div_mod zfloor_unique)
open RationalPrimeValuation (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p d P N x y : PTm n}

def slotReadings (f d P x : PTm 2) : ZB :=
  let atPrime := fun t => inst2 t (fstT (var 1 : PTm 2)) (sndT (var 1))
  let r := value (fstT (var 1)) (inst2 f (var 0) (atPrime x))
  let z := zfloor (ZT.ofNat (atPrime P)*r) (atPrime d)
  ⟨z.pos,z.neg⟩

theorem reading_at (f d P x : PTm 2) (i p y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((slotReadings f d P x).val i (pairT p y))
      (zfloor (ZT.ofNat (inst2 P p y)*value p (inst2 f i (inst2 x p y))) (inst2 d p y)) := by
  dsimp only [slotReadings,ZB.val]
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i,pairT p y] (zfloor
    (ZT.ofNat (inst2 P (fstT (var 1)) (sndT (var 1)))*
      value (fstT (var 1)) (inst2 f (var 0) (inst2 x (fstT (var 1)) (sndT (var 1)))))
    (inst2 d (fstT (var 1)) (sndT (var 1))))) _
  simp only [subst_zfloor,ZT.subst_ofNat,ZT.subst_mul,subst_value,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_zfloor,ZT.subst_ofNat,ZT.subst_mul,subst_value,subst_inst2]
  exact ZT.derive rfl

def exactSlots (f : PTm 2) (p d P N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    zrem (ZT.ofNat (Syn.shift P)*value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))
      (Syn.shift d) ≐ zero)

ipra_subst exactSlots [Syn.shift_subst,Syn.subst_shift,ZT.subst_mul,ZT.subst_ofNat,
  subst_value,subst_inst2,subst_zrem]

private theorem remainder_zero (v : ZT n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] dvd d P) :
    Γ ⊢[PRAAx] zrem (ZT.ofNat P*v) d ≐ zero := by
  have eq := eq_of_dvd' (Common.pos_of_one_le hd) h
  ipra_rw [eq] using [subst_zrem,ZT.subst_mul,ZT.subst_ofNat]
  let a := ZT.ofNat (d*quo P d)*v
  have z := zfloor_unique (ZT.ofNat (quo P d)*v) a d hd
    (by unfold a; ipra_zle 0) (by
      refine zle_of_comb (sl hd) ?_ (by znn)
      ipra_close [a,sl_def,one])
  have r := (zfloor_div_mod a d hd).andE₁
  change Γ ⊢[PRAAx] zrem a d ≐ zero
  ipra_lc [a,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat] 𝔞 d*ZT.toZ_eq z - ZT.toZ_eq r

theorem exact_of_multiple (f : PTm 2) (p N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] dvd d P) :
    Γ ⊢[PRAAx] exactSlots f p d P N x := by
  unfold exactSlots
  ipra_enter [_hi] with [hd,h] using [dvd,rem]
  exact remainder_zero _ hd h

private theorem entry_exact {d P x : PTm 2} {i : PTm n} (hd : Γ ⊢[PRAAx] le one (inst2 d p y))
    (h : Γ ⊢[PRAAx] zrem (ZT.ofNat (inst2 P p y)*value p (inst2 f i (inst2 x p y))) (inst2 d p y) ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (inst2 d p y)*(slotReadings f d P x).val i (pairT p y))
      (ZT.ofNat (inst2 P p y)*value p (inst2 f i (inst2 x p y))) := by
  have r := (zfloor_div_mod (ZT.ofNat (inst2 P p y)*
    value p (inst2 f i (inst2 x p y))) _ hd).andE₁
  have e := reading_at (Γ := Γ) f d P x i p y
  ipra_lc 𝔞 (inst2 d p y)*ZT.toZ_eq e - ZT.toZ_eq r - natEq h

theorem cleared_of_exact {d P x : PTm 2} (hd : Γ ⊢[PRAAx] le one (inst2 d p y))
    (obs : Γ ⊢[PRAAx] exactSlots f p (inst2 d p y) (inst2 P p y) N (inst2 x p y)) :
    Γ ⊢[PRAAx] clearedValues f (slotReadings f d P x) p (inst2 d p y) (inst2 P p y) N
      (inst2 x p y) (pairT p y) := by
  unfold clearedValues
  ipra_enter [hi] with [hd] using [subst_inst2]
  have h := obs.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst2] at h
  exact entry_exact hd h

variable {Δ : List (Fm PTm 2)}

theorem cleared_at {d P x N : PTm 2} (hd : Δ ⊢[PRAAx] le one d)
    (h : Δ ⊢[PRAAx] exactSlots f (var 0) d P N x) :
    Δ ⊢[PRAAx] clearedValues f (slotReadings f d P x) (var 0) d P N x (pairT (var 0) (var 1)) := by
  have t := cleared_of_exact (Γ := Δ) (p := var 0) (y := var 1) (f := f)
    (d := d) (P := P) (N := N) (x := x) (by rw [inst2_vars]; exact hd)
    (by simp only [inst2_vars]; exact h)
  simpa only [inst2_vars] using t

theorem cleared_at_multiple {d P : PTm 2} (f : PTm 2) (N x : PTm 2)
    (hd : Δ ⊢[PRAAx] le one d) (h : Δ ⊢[PRAAx] dvd d P) :
    Δ ⊢[PRAAx] clearedValues f (slotReadings f d P x) (var 0) d P N x (pairT (var 0) (var 1)) :=
  cleared_at hd (exact_of_multiple f _ N x hd h)

#print axioms reading_at
#print axioms exact_of_multiple
#print axioms cleared_at
#print axioms cleared_at_multiple

end LeanProofs.IPRA.Analysis.RationalProductValues
