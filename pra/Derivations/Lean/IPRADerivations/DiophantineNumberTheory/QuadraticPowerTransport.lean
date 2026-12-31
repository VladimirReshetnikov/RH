import IPRADerivations.DiophantineNumberTheory.QuadraticPowerRows
import IPRADerivations.Foundations.SignedActionCongruence

/-! # Scaling and congruence for quadratic powers

Multiplication by β^k acts on each coefficient pair by an integral
linear map. Thus it preserves a common signed factor and carries
congruent input columns to congruent output columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (entry split_all divide)
open SignedEuclidean (remainder same_residue same_remainder_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem multiple_at (f g r s : ZB) (T k x y j : PTm n) (c : ZT n)
    (hr : Γ ⊢[PRAAx] ZT.eq (f.val j x) (c * r.val j y))
    (hi : Γ ⊢[PRAAx] ZT.eq (g.val j x) (c * s.val j y)) :
    Γ ⊢[PRAAx]
      ZT.eq ((leftRow f g).val j (args T k x)) (c * (leftRow r s).val j (args T k y)) ⋏
      ZT.eq ((rightRow f g).val j (args T k x)) (c * (rightRow r s).val j (args T k y)) := by
  have p := power_entry (Γ := Γ) f g T k x j
  have q := power_entry (Γ := Γ) r s T k y j
  let u := power T k
  refine .andI ?_ ?_
  · ipra_zlc [entry,QT.mul,u] p.andE₁ - ZT.toZ Γ c * q.andE₁ +
      ZT.toZ Γ u.re * hr - ZT.toZ Γ (ZT.ofNat T * u.im) * hi
  · ipra_zlc [entry,QT.mul,u] p.andE₂ - ZT.toZ Γ c * q.andE₂ +
      ZT.toZ Γ u.im * hr + ZT.toZ Γ (u.re+u.im) * hi

theorem power_multiple (f g r s : ZB) (T k N x y : PTm n) (c : ZT n)
    (hr : Γ ⊢[PRAAx] ZB.multiple f r N x y c)
    (hi : Γ ⊢[PRAAx] ZB.multiple g s N x y c) :
    Γ ⊢[PRAAx]
      ZB.multiple (leftRow f g) (leftRow r s) N (args T k x) (args T k y) c ⋏
      ZB.multiple (rightRow f g) (rightRow r s) N (args T k x) (args T k y) c := by
  refine (split_all _ _ _).iffMp ?_
  ipra_enter [_hj] using [subst_args]
  exact multiple_at f g r s _ _ _ _ _ _ hr.allImpOpen hi.allImpOpen

private theorem mod_at (f g r s : ZB) (T k x y j K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] remainder (f.val j x) K ≐ remainder (r.val j y) K)
    (hi : Γ ⊢[PRAAx] remainder (g.val j x) K ≐ remainder (s.val j y) K) :
    Γ ⊢[PRAAx]
      remainder ((leftRow f g).val j (args T k x)) K ≐
        remainder ((leftRow r s).val j (args T k y)) K ⋏
      remainder ((rightRow f g).val j (args T k x)) K ≐
        remainder ((rightRow r s).val j (args T k y)) K := by
  have p := power_entry (Γ := Γ) f g T k x j
  have q := power_entry (Γ := Γ) r s T k y j
  let u := power T k
  let w := QT.mul (-ZT.ofNat T) (ZT.ofNat one) u
    (QT.sub (divide (entry f g j x) K) (divide (entry r s j y) K))
  have h := same_remainder_difference _ _ _ hk hr
  have e := same_remainder_difference _ _ _ hk hi
  refine .andI (same_residue _ _ _ w.re hk ?_) (same_residue _ _ _ w.im hk ?_)
  · ipra_zlc [entry,divide,QT.sub,QT.mul,w,u] p.andE₁ - q.andE₁ +
      ZT.toZ Γ u.re * h - ZT.toZ Γ (ZT.ofNat T * u.im) * e
  · ipra_zlc [entry,divide,QT.sub,QT.mul,w,u] p.andE₂ - q.andE₂ +
      ZT.toZ Γ u.im * h + ZT.toZ Γ (u.re+u.im) * e

theorem power_mod (f g r s : ZB) (T k N x y K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.sameMod f r N x y K)
    (hi : Γ ⊢[PRAAx] ZB.sameMod g s N x y K) :
    Γ ⊢[PRAAx]
      ZB.sameMod (leftRow f g) (leftRow r s) N (args T k x) (args T k y) K ⋏
      ZB.sameMod (rightRow f g) (rightRow r s) N (args T k x) (args T k y) K := by
  refine (split_all _ _ _).iffMp ?_
  ipra_enter [_hj] with [hk] using [subst_args]
  exact mod_at f g r s _ _ _ _ _ _ hk hr.allImpOpen hi.allImpOpen

#print axioms power_multiple
#print axioms power_mod

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
