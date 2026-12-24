import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation

/-! # Applying an identity on the units to a supported array

An equality only on the unit residues suffices for a linear identity
of dot products with a vector supported on those residues. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_term (a b c y : ZB) (N x z u w i : PTm n) (A B C : ZT n)
    (support : Γ ⊢[PRAAx] supported y N w) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] (gcd i N ≐ one) ⟶
      ZT.eq (A*a.val i x) (B*b.val i z+C*c.val i u)) :
    Γ ⊢[PRAAx] ZT.eq (A*a.val i x*y.val i w)
      (B*b.val i z*y.val i w+C*c.val i u*y.val i w) := by
  ipra_cases (eq_or_ne (gcd i N) one) as [unit,off] with [support,hi,h]
  · ipra_zlc ZT.toZ _ (y.val i w) * h.impE unit
  · ipra_zlc ZT.toZ _ (A*a.val i x-(B*b.val i z+C*c.val i u)) * off_units y w support hi off

theorem dot_units (a b c y : ZB) (N x z u w : PTm n) (A B C : ZT n)
    (support : Γ ⊢[PRAAx] supported y N w)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (gcd (var 0) (Syn.shift N) ≐ one) ⟶
      ZT.eq ((A.subst fun i => var i.succ) * a.val (var 0) (Syn.shift x))
        ((B.subst fun i => var i.succ) * b.val (var 0) (Syn.shift z) +
          (C.subst fun i => var i.succ) * c.val (var 0) (Syn.shift u)))) :
    Γ ⊢[PRAAx] ZT.eq (A * ZB.dot a y N x w)
      (B * ZB.dot b y N z w + C * ZB.dot c y N u w) := by
  refine ZB.dot_linear _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [support] using [subst_supported]
  exact weighted_term _ _ _ _ _ _ _ _ _ _ _ _ _ support hi (h.allOpen.wk.impE hi)

#print axioms dot_units

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
