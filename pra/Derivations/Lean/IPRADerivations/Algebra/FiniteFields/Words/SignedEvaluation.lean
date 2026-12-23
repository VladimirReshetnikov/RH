import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalFrobenius
import IPRADerivations.Algebra.FiniteFields.Words.SignedFrobenius

/-! # Frobenius on values A(x) + b C(x)

Read L base-p digits of each coefficient word. The length is
independent of the extension degree. Vanishing at one pair implies
vanishing along its entire Frobenius orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open OrbitRead (scan subst_scan scan_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b z D u A C L : PTm n}

def signedValue (p d H x b A C L : PTm n) :=
  plus p d (scan p d H x A L L) (mul p d H b (scan p d H x C L L))

ipra_subst signedValue [subst_plus,subst_mul,subst_scan]

theorem signed_value_lt (h : Γ ⊢[PRAAx] valid p d H) (x b A C L : PTm n) :
    Γ ⊢[PRAAx] lt (signedValue p d H x b A C L) (pw p d) :=
  plus_lt h (scan_lt h _ _ _ _) (bound h _ _)

theorem signed_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (A C L k : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (signedValue p d H x b A C L) k ≐
      signedValue p d H (conjugate p d H x k) (conjugate p d H b k) A C L := by
  unfold signedValue
  refine (Annihilator.iterate_add h (scan_lt h _ _ _ _) (bound h _ _) k).eqTrans ?_
  refine congr_plus _ _ (Minimal.scan_conjugate h hx A k L L) ?_
  refine (power_product h hb (scan_lt h x C L L) (pw p k)).eqTrans ?_
  exact mul_congr_right _ _ _ _ (Minimal.scan_conjugate h hx C k L L)

theorem signed_zero_conjugate (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (van : Γ ⊢[PRAAx] signedValue p d H x b A C L ≐ zero) (k : PTm n) :
    Γ ⊢[PRAAx] signedValue p d H (conjugate p d H x k) (conjugate p d H b k) A C L ≐ zero := by
  refine (signed_conjugate h hx hb A C L k).eqSymm.eqTrans ?_
  ipra_rw [van] using [subst_conjugate]
  exact Annihilator.iterate_const h (pos h) k

theorem signed_zero_even (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero)
    (van : Γ ⊢[PRAAx] signedValue p d H (power p d H z u) b A C L ≐ zero) (i : PTm n) :
    Γ ⊢[PRAAx] signedValue p d H (power p d H z (rem (u * pw p (two*i)) D)) b A C L ≐ zero := by
  have pair := frobenius_pair_even h hz ord hb flip u i
  have eq := signed_zero_conjugate h (power_lt h z u) hb van (two*i)
  ipra_rw [pair.andE₁,pair.andE₂] at eq using [subst_signedValue]
  exact eq

theorem signed_zero_odd (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero)
    (van : Γ ⊢[PRAAx] signedValue p d H (power p d H z u) b A C L ≐ zero) (i : PTm n) :
    Γ ⊢[PRAAx] signedValue p d H (power p d H z (rem (u * pw p (succ (two*i))) D))
      (power p d H b p) A C L ≐ zero := by
  have pair := frobenius_pair_odd h hz ord hb flip u i
  have eq := signed_zero_conjugate h (power_lt h z u) hb van (succ (two*i))
  ipra_rw [pair.andE₁,pair.andE₂] at eq using [subst_signedValue]
  exact eq

#print axioms signed_value_lt
#print axioms signed_conjugate
#print axioms signed_zero_conjugate
#print axioms signed_zero_even
#print axioms signed_zero_odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
