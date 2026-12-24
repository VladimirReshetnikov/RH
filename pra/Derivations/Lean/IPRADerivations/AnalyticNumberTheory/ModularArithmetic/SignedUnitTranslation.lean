import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitPermutation
import IPRADerivations.Foundations.SignedDotProduct
import IPRADerivations.Core.SignedLinearCombination

/-! # Multiplicative translation of signed arrays

Pulling back both arguments of a dot product by the same unit leaves
the product unchanged. Support on the units is preserved even when
the multiplier is a nonunit. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s i : PTm n}

def params (N s x : PTm n) := pairT N (pairT s x)
ipra_subst params [subst_pairT]

def pull (f : ZB) : ZB :=
  ZB.bundle (k := 2) (f.val (rem (var 2 * var 0) (var 1)) (var 3))

theorem pull_at (f : ZB) (N s x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((pull f).val i (params N s x)) (f.val (rem (s*i) N) x) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2) (f.val (rem (var 2 * var 0) (var 1)) (var 3))
    i ![N,s,x]
  rw [ZB.subst_val] at h
  simp only [rem,subst_ap2,Syn.subst_var,Matrix.cons_val,PTm.subst_mul] at h
  exact h

private theorem pull_product (f g : ZB) (N s x y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((ZB.dotBody (pull f) (pull g)).val i (pairT (params N s x) (params N s y)))
      ((ZB.dotBody f g).val (rem (s*i) N) (pairT x y)) := by
  ipra_zlc ZB.dot_at (Γ := Γ) (pull f) (pull g) (params N s x) (params N s y) i +
    ZT.toZ Γ ((pull g).val i (params N s y)) * pull_at (Γ := Γ) f N s x i +
    ZT.toZ Γ (f.val (rem (s*i) N) x) * pull_at (Γ := Γ) g N s y i -
    ZB.dot_at (Γ := Γ) f g x y (rem (s*i) N)

theorem pull_dot (f g : ZB) (x y : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot (pull f) (pull g) N (params N s x) (params N s y))
      (ZB.dot f g N x y) := by
  unfold ZB.dot
  refine sum_eq_of_pos _ _ _ _ hn us ?_
  ipra_enter [_hi] using [subst_pairT,subst_params]
  exact pull_product f g _ _ _ _ _

def supported (f : ZB) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (gcd (var 0) (Syn.shift N) ≐ one) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero))

ipra_subst supported [↓Gcd.subst_gcd,ZB.subst_val,ZT.subst_eq,ZT.subst_ofNat]

theorem off_units (f : ZB) (x : PTm n) (h : Γ ⊢[PRAAx] supported f N x)
    (hi : Γ ⊢[PRAAx] lt i N) (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (ZT.ofNat zero) := by
  unfold supported at h
  ipra_elim h at i with [hi,off] using [↓Gcd.subst_gcd,ZB.subst_val,ZT.subst_eq,ZT.subst_ofNat]

private theorem pull_off (f : ZB) (x s : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] supported f N x) (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((pull f).val i (params N s x)) (ZT.ofNat zero) := by
  have nz := Common.pos_of_one_le hn
  have bad : Γ ⊢[PRAAx] neg (gcd (rem (s*i) N) N ≐ one) :=
    .impI (off.wk.impE (CoprimeModulus.cop_of_mul nz.wk
      ((Euler.gcd_remainder_left nz.wk (s*i)).eqSymm.eqTrans .hyp0)))
  have step := off_units f x h (div_mod_at nz).andE₂ bad
  ipra_zlc pull_at (Γ := Γ) f N s x i + step

theorem pull_supported (f : ZB) (x s : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] supported f N x) :
    Γ ⊢[PRAAx] supported (pull f) N (params N s x) := by
  unfold supported
  ipra_enter [_hi,off] with [hn,h] using [subst_params,subst_supported,↓Gcd.subst_gcd]
  exact pull_off f _ _ hn h off

#print axioms subst_params
#print axioms pull_at
#print axioms pull_dot
#print axioms subst_supported
#print axioms off_units
#print axioms pull_supported

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
