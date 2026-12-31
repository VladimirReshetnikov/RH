import IPRADerivations.Algebra.QuadraticActionResidue

/-! # A principal divisibility test passes to quadratic linear combinations

For entries fᵢ + ω gᵢ and weights rᵢ + ω sᵢ, compute the sum of products
in two passes with integer weights. Divisibility of the conjugate products
is preserved for every positive modulus, including a cleared denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder zero_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairDot (f g r : ZB) (N x y : PTm n) : QT n :=
  ⟨ZB.dot f r N x y, ZB.dot g r N x y⟩

def image (f g r s : ZB) (a b : ZT n) (N x y : PTm n) : QT n :=
  QT.add (pairDot f g r N x y)
    (QT.mul a b ⟨ZT.ofNat zero, ZT.ofNat one⟩ (pairDot f g s N x y))

theorem form_dot (f g r : ZB) (u v : ZT n) (N x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot (form f g) r N (args u v x) y)
      (u * ZB.dot f r N x y + v * ZB.dot g r N x y) := by
  refine ZB.combination_dot (form f g) f g r N (args u v x) x x y u v ?_
  unfold ZB.combination
  ipra_enter [_hi] using [subst_args]
  exact form_at f g _ _ _ _

theorem pairDot_test (f g r : ZB) (a b : ZT n) (π : QT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ ⊢[PRAAx] test a b π (pairDot f g r N x y) K := by
  have p := (ZB.testDiv_join (form f g) (form f g) N N (realArgs a b π x) (imagArgs π x) K hk).iffMp h
  refine .andI (zero_of_equal hk ?_ (ZB.dot_divisible _ r N _ y K hk p.andE₁))
    (zero_of_equal hk ?_ (ZB.dot_divisible _ r N _ y K hk p.andE₂))
  · have e := form_dot (Γ := Γ) f g r (π.re+b*π.im) (-(a*π.im)) N x y
    ipra_zlc [QT.mul,QT.conj,pairDot,realArgs] -e
  · have e := form_dot (Γ := Γ) f g r (-π.im) π.re N x y
    ipra_zlc [QT.mul,QT.conj,pairDot,imagArgs] -e

/-- A rectangular integer matrix preserves the test on a quadratic column. -/
theorem principal_action (R f g : ZB) (a b : ZT n) (π : QT n) (K L N p x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ ⊢[PRAAx] le one (principalBit (ZB.action R f) (ZB.action R g) a b π K L
      (ZB.actionArgs N p x)) := by
  refine (column_test _ _ _ _ _ _ _ _ hk).iffMpr (.allImpI ?_)
  have pos := Order.shift_one_le hk
  rw [show Syn.shift (ZB.actionArgs N p x) =
    ZB.actionArgs (Syn.shift N) (Syn.shift p) (Syn.shift x) from ZB.subst_actionArgs _ _ _ _]
  refine (test_congr _ _ _ _ _ _ pos.wk ?_).iffMpr
    (pairDot_test _ _ R _ _ _ _ _ _ (pairT (var 0) (Syn.shift p)) pos (shifted_bit _ _ _ _ _ _ _ _ h)).wk
  exact .andI (ZT.eq_trans (ZB.action_at _ _ _ _ _ _) (ZB.dot_flip _ _ _ _ _))
    (ZT.eq_trans (ZB.action_at _ _ _ _ _ _) (ZB.dot_flip _ _ _ _ _))

/-- Closure under u + w v for an arbitrary quadratic weight w. -/
theorem test_add_mul (a b : ZT n) (π u v w : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hu : Γ ⊢[PRAAx] test a b π u K)
    (hv : Γ ⊢[PRAAx] test a b π v K) :
    Γ ⊢[PRAAx] test a b π (QT.add u (QT.mul a b w v)) K := by
  let U := QT.mul a b (QT.conj b π) u
  let V := QT.mul a b (QT.conj b π) v
  have p := scale_divide U K hk hu
  have q := scale_divide V K hk hv
  refine integral_of_scale (QT.mul a b (QT.conj b π) (QT.add u (QT.mul a b w v)))
    (QT.add (divide U K) (QT.mul a b w (divide V K))) K hk (.andI ?_ ?_)
  · ipra_zlc [U,V,scale,QT.mul,QT.add] p.andE₁ + ZT.toZ Γ w.re * q.andE₁ +
      ZT.toZ Γ (a*w.im) * q.andE₂
  · ipra_zlc [U,V,scale,QT.mul,QT.add] p.andE₂ + ZT.toZ Γ w.im * q.andE₁ +
      ZT.toZ Γ (w.re+b*w.im) * q.andE₂

theorem test_mul (a b : ZT n) (π w v : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hv : Γ ⊢[PRAAx] test a b π v K) :
    Γ ⊢[PRAAx] test a b π (QT.mul a b w v) K := by
  refine (test_congr a b π _ _ K hk ?_).iffMpr
    (test_add_mul a b π v v (QT.sub w QT.one) K hk hv hv)
  refine QT.derive a b ?_
  simp only [QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_one]
  ring

theorem image_test (f g r s : ZB) (a b : ZT n) (π : QT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ ⊢[PRAAx] test a b π (image f g r s a b N x y) K :=
  test_add_mul a b π _ _ ⟨ZT.ofNat zero, ZT.ofNat one⟩ K hk
    (pairDot_test f g r a b π K N x y hk h) (pairDot_test f g s a b π K N x y hk h)

/-- A row of an integral quadratic-linear map is known modulo H D.
If the source column divided by H belongs to (π), any representative
z of its image has the form H π w, with w computed from z. -/
def imageLaw (f g r s : ZB) (a b : ZT n) (π z : QT n) (D H N x y : PTm n) :=
  let K := H*D
  let v := image f g r s a b N x y
  let w := quotient a b π z K
  le one (principalBit f g a b π K N x) ⋏
    (remainder z.re K ≐ remainder v.re K ⋏ remainder z.im K ≐ remainder v.im K) ⟶
      QT.eqFm z (scale (ZT.ofNat H) (QT.mul a b π w))

theorem image_quotient (f g r s : ZB) (a b : ZT n) (π z : QT n) (D H N x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm a b π) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] imageLaw f g r s a b π z D H N x y := by
  have hk := Common.one_le_mul _ _ hh hd
  unfold imageLaw
  ipra_enter [h] with [hd,hh,hn,hk]
  ipra_rcases h as ⟨hit,hr,hi⟩
  have e := test_mod a b π z (image f g r s a b N x y) _ hk hr hi
  exact fraction_quotient _ _ _ _ _ _ hd hh hn
    (e.iffMpr (image_test f g r s _ _ _ _ _ _ _ hk hit))

#print axioms image_quotient

#print axioms form_dot
#print axioms pairDot_test
#print axioms principal_action
#print axioms test_add_mul
#print axioms test_mul
#print axioms image_test

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
