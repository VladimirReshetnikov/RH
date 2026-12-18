import IPRADerivations.Foundations.NaturalGram
import IPRADerivations.Foundations.SignedSums

/-! # Passing from four unsigned dot products to a signed square sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedGram

open_ipra
open NaturalGram (dot dot_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y K : PTm n}

def square (f : ZB) : ZB :=
  ⟨addBody (f.pos*f.pos) (f.neg*f.neg), addBody (f.pos*f.neg) (f.neg*f.pos)⟩

theorem square_at (f : ZB) (i x : PTm n) :
    (square f).val i x = ZT.sq (f.val i x) := by
  unfold square ZB.val
  simp only [addBody,inst2,PTm.subst_mul,PTm.subst_add]
  rfl

theorem norm_congr (f g : ZB) (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq ((square f).sum N x) ((square g).sum N y) := by
  refine ZT.derive (ZB.toZ_sum_congr _ _ _ _ _ ?_)
  ipra_enter [hi] using [ZB.subst_val]
  rw [square_at,square_at]
  apply ZT.derive
  rw [ZT.toZ_sq,ZT.toZ_sq]
  exact congrArg (fun z => z^2) (ZT.toZ_eq (h.allOpen.wk.impE hi))

private theorem cross (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody (f*g) (g*f))) N x ≐ dot f g N x x + dot g f N x x :=
  (sum_add _ _ _ _).eqTrans (congrAdd (dot_same _ _ _ _).eqSymm (dot_same _ _ _ _).eqSymm)

private theorem diagonal (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody (f*f) (g*g))) N x ≐ dot f f N x x + dot g g N x x :=
  (sum_add _ _ _ _).eqTrans (congrAdd (dot_same _ _ _ _).eqSymm (dot_same _ _ _ _).eqSymm)

theorem norm_scale (f g : Bool → PTm 2)
    (h : ∀ l r : Bool, Γ ⊢[PRAAx] dot (f l) (f r) N x x ≐ K*dot (g l) (g r) N y y) :
    Γ ⊢[PRAAx] ZT.eq ((square ⟨f true, f false⟩).sum N x)
      (ZT.ofNat K * (square ⟨g true, g false⟩).sum N y) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_sum,ZB.toZ_sum]
  dsimp only [square]
  rw [natEq (diagonal _ _ _ _),natEq (cross _ _ _ _),natEq (diagonal _ _ _ _),natEq (cross _ _ _ _)]
  simp only [Q.mk_add,map_add]
  rw [natEq (h true true),natEq (h false false),natEq (h true false),natEq (h false true)]
  simp only [Q.mk_mul,map_mul]
  ring

#print axioms norm_congr
#print axioms norm_scale

end LeanProofs.IPRA.Foundations.SignedGram
