import IPRADerivations.Algebra.QuadraticPrincipalImage

/-! # Quadratic row products as sums of quadratic entries

For ω² = a + bω the coefficient of ω in (r + ωs)(f + ωg) is
rg + s(f + bg). Combining f and g first lets both coordinates
use the same pair of signed dot products. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_congr (f g r s u v : ZB) (a b : ZT n) (N x y z : PTm n)
    (hf : Γ ⊢[PRAAx] ZB.sameOn f u N x z) (hg : Γ ⊢[PRAAx] ZB.sameOn g v N x z) :
    Γ ⊢[PRAAx] QT.eqFm (image f g r s a b N x y) (image u v r s a b N z y) := by
  have refl (t : ZB) : Γ ⊢[PRAAx] ZB.sameOn t t N y y := .allImpI (ZT.eq_refl _)
  refine .andI ?_ ?_
  · ipra_zlc [image,QT.add,QT.mul,pairDot] ZB.dot_sameOn hf (refl r) +
      ZT.toZ Γ a * ZB.dot_sameOn hg (refl s)
  · ipra_zlc [image,QT.add,QT.mul,pairDot] ZB.dot_sameOn hg (refl r) +
      ZB.dot_sameOn hf (refl s) + ZT.toZ Γ b * ZB.dot_sameOn hg (refl s)

private theorem two_dots (f g r s u : ZB) (a : ZT n) (N x w y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (u.val (var 0) (Syn.shift z))
        (r.val (var 0) (Syn.shift y) * f.val (var 0) (Syn.shift x) +
          liftZ a * s.val (var 0) (Syn.shift y) * g.val (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] ZT.eq (u.sum N z) (ZB.dot f r N x y + a * ZB.dot g s N w y) := by
  have e := ZB.sum_linear (Γ := Γ) u (ZB.dotBody f r) (ZB.dotBody g s)
    N z (pairT x y) (pairT w y) (ZT.ofNat one) (ZT.ofNat one) a (by
      refine .allImpI ?_
      rw [shift_pairT,shift_pairT]
      simp only [ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
      ipra_scope i sh Δ
      ipra_zlc [liftZ] h.allImpOpen - ZB.dot_at f r (sh x) (sh y) i -
        ZT.toZ Δ (liftZ a) * ZB.dot_at g s (sh w) (sh y) i)
  ipra_zlc [ZB.dot] e

theorem image_of_products (f g r s u v : ZB) (a b : ZT n) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (entry u v (var 0) (Syn.shift z))
        (QT.mul (liftZ a) (liftZ b) (entry r s (var 0) (Syn.shift y))
          (entry f g (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] QT.eqFm (image f g r s a b N x y) ⟨u.sum N z,v.sum N z⟩ := by
  refine .andI ?_ ?_
  · have e := two_dots f g r s u a N x x y z (.allImpI h.allImpOpen.andE₁)
    ipra_zlc [image,QT.add,QT.mul,pairDot] -e
  · have e := two_dots (Γ := Γ) g (form f g) r s v (ZT.ofNat one)
      N x (args (ZT.ofNat one) b x) y z (by
        refine .allImpI ?_
        simp only [liftZ,Syn.shift,subst_args,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
        refine ZT.eq_trans h.allImpOpen.andE₂ ?_
        apply ZT.derive
        simp only [entry,QT.mul,ZT.toZ_add,ZT.toZ_mul]
        rw [ZT.toZ_eq (form_at _ _ _ _ _ _)]
        ipra_close [Syn.shift,liftZ,one])
    ipra_zlc [image,QT.add,QT.mul,pairDot] -e - form_dot f g s (ZT.ofNat one) b N x y

private def productBody (f g r s : ZB) : QT 7 :=
  QT.mul ⟨var 1,var 2⟩ ⟨var 3,var 4⟩
    (entry r s (var 0) (var 6)) (entry f g (var 0) (var 5))

def productsRe (f g r s : ZB) := ZB.bundle (productBody f g r s).re
def productsIm (f g r s : ZB) := ZB.bundle (productBody f g r s).im

theorem products_at (f g r s : ZB) (a b : ZT n) (x y i : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (entry (productsRe f g r s) (productsIm f g r s) i (args a b (pairT x y)))
      (QT.mul a b (entry r s i y) (entry f g i x)) := by
  let w := ![a.pos,a.neg,b.pos,b.neg,x,y]
  have u := ZB.bundle_at (Γ := Γ) (productBody f g r s).re i w
  have v := ZB.bundle_at (Γ := Γ) (productBody f g r s).im i w
  simp only [w,productBody,QT.mul,entry,ZT.subst_add,ZT.subst_mul,ZB.subst_val] at u v
  exact .andI u v

theorem image_sum (f g r s : ZB) (a b : ZT n) (N x y : PTm n) :
    let z := args a b (pairT x y)
    Γ ⊢[PRAAx] QT.eqFm (image f g r s a b N x y)
      ⟨(productsRe f g r s).sum N z,(productsIm f g r s).sum N z⟩ := by
  intro z
  refine image_of_products f g r s _ _ a b N x y z (.allImpI ?_)
  simp only [z,Syn.shift,subst_args,subst_pairT]
  exact products_at f g r s _ _ _ _ _

#print axioms products_at
#print axioms image_sum
#print axioms image_congr
#print axioms image_of_products

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
