import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitRestriction
import IPRADerivations.Foundations.SignedDotProduct
import IPRADerivations.Core.InductTactics

/-! # Linearity of the signed dot product over unit residues

Restrict the common weight to units. This lets the three arrays satisfy
their pointwise linear identity just on the units below the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitDot (f x : ZB) (L a w : PTm n) := ZB.dot f (unitPart x) L a (pairT L w)
ipra_subst unitDot [ZB.subst_dot,subst_pairT]

private theorem restricted_term (x : ZB) (L w i : PTm n) {F G H B C : ZT n}
    (rel : Γ ⊢[PRAAx] (gcd i L ≐ one) ⟶ ZT.eq F (B*G + C*H)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * F * (unitPart x).val i (pairT L w))
      (B * G * (unitPart x).val i (pairT L w) + C * H * (unitPart x).val i (pairT L w)) := by
  ipra_cases (eq_or_ne (gcd i L) one) as [ui,off] with [rel]
  · ipra_zlc ZT.toZ _ ((unitPart x).val i (pairT L w)) * rel.impE ui
  · ipra_zlc ZT.toZ _ (F - (B*G + C*H)) * unit_part_off x w off

theorem unit_dot_linear (f g h x : ZB) (L a b c w : PTm n) (B C : ZT n)
    (rel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      (gcd (var 0) (Syn.shift L) ≐ one) ⟶
      ZT.eq (f.val (var 0) (Syn.shift a))
        ((B.subst fun i => var i.succ) * g.val (var 0) (Syn.shift b) +
          (C.subst fun i => var i.succ) * h.val (var 0) (Syn.shift c)))) :
    Γ ⊢[PRAAx] ZT.eq (unitDot f x L a w) (B * unitDot g x L b w + C * unitDot h x L c w) := by
  have step := ZB.dot_linear (Γ := Γ) f g h (unitPart x) L a b c (pairT L w) (ZT.ofNat one) B C (by
    ipra_enter [hi] using [subst_pairT,ZT.subst_ofNat]
    exact restricted_term x _ _ _ (rel.allOpen.wk.impE hi))
  ipra_zlc [unitDot] step

private theorem zero_case {F : ZT n} (h : Γ ⊢[PRAAx] ZT.eq F (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq F (ZT.ofNat zero * F + ZT.ofNat zero * F) := by
  ipra_zlc h

theorem unit_dot_zero (f x : ZB) (L a w : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      (gcd (var 0) (Syn.shift L) ≐ one) ⟶ ZT.eq (f.val (var 0) (Syn.shift a)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (unitDot f x L a w) (ZT.ofNat zero) := by
  have step := unit_dot_linear (Γ := Γ) f f f x L a a a w (ZT.ofNat zero) (ZT.ofNat zero) (by
    ipra_enter [hi,ui] using [↓Gcd.subst_gcd,ZT.subst_ofNat]
    exact zero_case ((h.allOpen.wk2.impE hi).impE ui))
  ipra_zlc step

#print axioms subst_unitDot
#print axioms unit_dot_linear
#print axioms unit_dot_zero

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
