import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection

/-! # Moving a unit translation across a signed moment

Translating the test array by r replaces the shift s of the first
array by s/r modulo N. Only r needs to be a unit for this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open ModularArithmetic (inverseResidue subst_inverseResidue inverse_residue_mul undo_unit_mod)
open LeanProofs.IPRA.Division (rem_idempotent rem_mul_congr_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient_unit {N r s : PTm n} (hn : Γ ⊢[PRAAx] le two N)
    (ur : Γ ⊢[PRAAx] gcd r N ≐ one) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] gcd (rem (s * inverseResidue r N) N) N ≐ one :=
  Euler.cop_rem hn (Euler.cop_mul hn us (UnitReflection.inverse_row hn ur).andE₂.andE₁)

theorem quotient_index (s i : PTm n) {N r : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (ur : Γ ⊢[PRAAx] gcd r N ≐ one) :
    Γ ⊢[PRAAx] rem (rem (s * inverseResidue r N) N * rem (r*i) N) N ≐ rem (s*i) N := by
  have pos := Common.pos_of_two_le hn
  have inv := (rem_of_eq (mul_comm r (inverseResidue r N))).eqTrans (inverse_residue_mul r N pos ur)
  have back := undo_unit_mod N r (inverseResidue r N) i (le_trans Common.one_le_two hn) inv
  refine (rem_mul_congr_all (rem_idempotent pos) (.eqRefl (rem (rem (r*i) N) N))).eqTrans ?_
  refine (rem_of_eq (mul_assoc _ _ _)).eqTrans ?_
  exact rem_mul_congr_all (.eqRefl (rem s N)) back

private theorem compose (f : ZB) (x s i : PTm n) {N r : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (ur : Γ ⊢[PRAAx] gcd r N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((pull f).val i (params N s x))
      ((pull (pull f)).val i (params N r (params N (rem (s * inverseResidue r N) N) x))) := by
  apply ZT.derive
  rw [ZT.toZ_eq (pull_at f _ _ _ _),ZT.toZ_eq (pull_at (pull f) _ _ _ _),
    ZT.toZ_eq (pull_at f _ _ _ _)]
  exact ZB.toZ_val_congr f (quotient_index s i hn ur).eqSymm (.eqRefl x)

theorem moment_pull (f y : ZB) (x z s : PTm n) {N r : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (ur : Γ ⊢[PRAAx] gcd r N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (moment f (pull y) N x (params N r z) s)
      (moment f y N x z (rem (s * inverseResidue r N) N)) := by
  have h := pull_dot (pull f) y (params N (rem (s * inverseResidue r N) N) x) z
    (le_trans Common.one_le_two hn) ur
  unfold moment
  apply ZT.derive
  rw [← ZT.toZ_eq h]
  refine ZT.toZ_eq (ZB.dot_congr _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [_hi] with [hn,ur] using [subst_params,↓Gcd.subst_gcd,rem,subst_ap2,subst_inverseResidue]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (compose f _ _ _ hn ur)]

#print axioms quotient_unit
#print axioms quotient_index
#print axioms moment_pull

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
