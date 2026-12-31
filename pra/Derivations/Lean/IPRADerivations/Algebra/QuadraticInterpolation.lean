import IPRADerivations.Algebra.QuadraticPrincipalImage

/-! # Interpolation of two quadratic columns

In the basis 1, ω with ω² = a + bω, the combination u + e(v−u)
is the sum of (1−e)u and ev. The two coordinates of each summand
are signed linear forms. The same four forms interpolate dot products
against any common row of integer weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mix (a b : ZT n) (e u v : QT n) :=
  QT.add u (QT.mul a b e (QT.sub v u))

private def weights (a b : ZT n) (e : QT n) (x y : PTm n) : Fin 4 → PTm n :=
  ![args (ZT.ofNat one - e.re) (-(a*e.im)) x, args e.re (a*e.im) y,
    args (-e.im) (ZT.ofNat one - (e.re+b*e.im)) x, args e.im (e.re+b*e.im) y]

def mixArgs (a b : ZT n) (e : QT n) (x y : PTm n) := pairVector 3 (weights a b e x y)

theorem subst_mixArgs {m : ℕ} (σ : Fin n → PTm m) (a b : ZT n) (e : QT n) (x y : PTm n) :
    Syn.subst σ (mixArgs a b e x y) = mixArgs (a.subst σ) (b.subst σ)
      ⟨e.re.subst σ, e.im.subst σ⟩ (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [mixArgs,weights,pairVector,Matrix.cons_val_zero,Matrix.cons_val_succ,subst_pairT,
    subst_args,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,ZT.subst_sub,ZT.subst_ofNat,one,
    PTm.subst_succ,PTm.subst_zero]

private def addRows (u v : ZB) (i j : Fin 4) : ZB :=
  ZB.bundle (k := 3) (u.val (var 0) (var i.succ) + v.val (var 0) (var j.succ))

def mixRe (f g r s : ZB) := addRows (form f g) (form r s) 0 1
def mixIm (f g r s : ZB) := addRows (form f g) (form r s) 2 3

private theorem add_at (u v : ZB) (i j : Fin 4) (p : Fin 4 → PTm n) (l : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((addRows u v i j).val l (pairVector 3 p))
      (u.val l (p i) + v.val l (p j)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 3)
    (u.val (var 0) (var i.succ) + v.val (var 0) (var j.succ)) l p
  simp only [ZT.subst_add,ZB.subst_val,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_succ] at h
  exact h

private theorem add_dot (u v t : ZB) (i j : Fin 4) (p : Fin 4 → PTm n) (N w : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot (addRows u v i j) t N (pairVector 3 p) w)
      (ZB.dot u t N (p i) w + ZB.dot v t N (p j) w) := by
  have h := ZB.combination_dot (Γ := Γ) (addRows u v i j) u v t N (pairVector 3 p)
    (p i) (p j) w (ZT.ofNat one) (ZT.ofNat one) (by
      unfold ZB.combination
      ipra_enter_only [_hi]
      simp only [pairVector,shift_pairT,ZT.subst_ofNat,one,PTm.subst_zero,PTm.subst_succ]
      ipra_scope l sh Δ
      refine ZT.eq_trans (add_at (Γ := Δ) u v i j (fun r => sh (p r)) l) ?_
      apply ZT.derive
      simp [l,sh,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat])
  ipra_zlc h

private theorem coordinates_mix (a b : ZT n) (e u v z : QT n) {p q r s : ZT n}
    (hr : Γ ⊢[PRAAx] ZT.eq z.re (p+q)) (hi : Γ ⊢[PRAAx] ZT.eq z.im (r+s))
    (h₀ : Γ ⊢[PRAAx] ZT.eq p ((ZT.ofNat one - e.re)*u.re + -(a*e.im)*u.im))
    (h₁ : Γ ⊢[PRAAx] ZT.eq q (e.re*v.re + (a*e.im)*v.im))
    (h₂ : Γ ⊢[PRAAx] ZT.eq r (-e.im*u.re + (ZT.ofNat one - (e.re+b*e.im))*u.im))
    (h₃ : Γ ⊢[PRAAx] ZT.eq s (e.im*v.re + (e.re+b*e.im)*v.im)) :
    Γ ⊢[PRAAx] QT.eqFm z (mix a b e u v) := by
  refine .andI ?_ ?_
  · ipra_zlc [mix,QT.add,QT.mul,QT.sub] hr + h₀ + h₁
  · ipra_zlc [mix,QT.add,QT.mul,QT.sub] hi + h₂ + h₃

theorem mix_at (f g r s : ZB) (a b : ZT n) (e : QT n) (x y j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (entry (mixRe f g r s) (mixIm f g r s) j (mixArgs a b e x y))
      (mix a b e (entry f g j x) (entry r s j y)) := by
  let p := weights a b e x y
  exact coordinates_mix a b e (entry f g j x) (entry r s j y) _
    (add_at (form f g) (form r s) 0 1 p j) (add_at (form f g) (form r s) 2 3 p j)
    (form_at f g (ZT.ofNat one - e.re) (-(a*e.im)) x j) (form_at r s e.re (a*e.im) y j)
    (form_at f g (-e.im) (ZT.ofNat one - (e.re+b*e.im)) x j) (form_at r s e.im (e.re+b*e.im) y j)

theorem mix_dot (f g r s t : ZB) (a b : ZT n) (e : QT n) (N x y w : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (pairDot (mixRe f g r s) (mixIm f g r s) t N (mixArgs a b e x y) w)
      (mix a b e (pairDot f g t N x w) (pairDot r s t N y w)) := by
  let p := weights a b e x y
  exact coordinates_mix a b e (pairDot f g t N x w) (pairDot r s t N y w) _
    (add_dot (form f g) (form r s) t 0 1 p N w) (add_dot (form f g) (form r s) t 2 3 p N w)
    (form_dot f g t (ZT.ofNat one - e.re) (-(a*e.im)) N x w) (form_dot r s t e.re (a*e.im) N y w)
    (form_dot f g t (-e.im) (ZT.ofNat one - (e.re+b*e.im)) N x w)
    (form_dot r s t e.im (e.re+b*e.im) N y w)

#print axioms subst_mixArgs
#print axioms mix_at
#print axioms mix_dot

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
