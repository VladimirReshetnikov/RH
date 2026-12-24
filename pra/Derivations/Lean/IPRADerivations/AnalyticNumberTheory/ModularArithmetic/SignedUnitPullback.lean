import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Pulling a multiplicative shift back to the test vector

A unit acting on the first factor of a moment acts by its inverse
on the second factor. A lift of the unit to any multiple of the
modulus has the same effect after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open ModularArithmetic (inverseResidue subst_inverseResidue inverse_residue_mul undo_unit_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pull_inverse_at (y : ZB) (z u : PTm n) {N s : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((pull y).val (rem (s*u) N) (params N (inverseResidue s N) z))
      (y.val (rem u N) z) := by
  have inv := (rem_of_eq (mul_comm s (inverseResidue s N))).eqTrans
    (inverse_residue_mul s N (Common.pos_of_two_le hn) us)
  have back := undo_unit_mod N s (inverseResidue s N) u (le_trans Common.one_le_two hn) inv
  apply ZT.derive
  rw [ZT.toZ_eq (pull_at _ _ _ _ _)]
  exact ZB.toZ_val_congr y back (.eqRefl z)

theorem moment_pullback (f y : ZB) (x z : PTm n) {N s : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (moment f y N x z s)
      (ZB.dot f (pull y) N x (params N (inverseResidue s N) z)) := by
  have h := pull_dot f (pull y) x (params N (inverseResidue s N) z) (le_trans Common.one_le_two hn) us
  unfold moment
  apply ZT.derive
  rw [← ZT.toZ_eq h]
  refine ZT.toZ_eq (ZB.dot_congr _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [hi] with [hn,us] using [subst_params,↓Gcd.subst_gcd,subst_inverseResidue]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (pull_at (pull y) _ _ _ _),
    ZT.toZ_eq (pull_inverse_at y _ _ hn us),ZB.toZ_val_congr y (Euler.rem_small hn hi) (.eqRefl _)]

theorem pull_lift_at (y : ZB) (z u : PTm n) {N s t m : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (ht : Γ ⊢[PRAAx] rem t N ≐ rem s N) :
    Γ ⊢[PRAAx] ZT.eq ((pull y).val (rem (rem (t*u) (N*m)) N) (params N (inverseResidue s N) z))
      (y.val (rem u N) z) := by
  have full : Γ ⊢[PRAAx] dvd N (N*m) := dvd_of_multiple (.eqRefl _)
  have step : Γ ⊢[PRAAx] rem (rem (t*u) (N*m)) N ≐ rem (s*u) N :=
    (rem_rem_of_dvd full).eqTrans (Division.rem_mul_congr_all ht (.eqRefl (rem u N)))
  apply ZT.derive
  rw [ZB.toZ_val_congr (pull y) step (.eqRefl _)]
  exact ZT.toZ_eq (pull_inverse_at y z u hn us)

#print axioms pull_inverse_at
#print axioms moment_pullback
#print axioms pull_lift_at

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
