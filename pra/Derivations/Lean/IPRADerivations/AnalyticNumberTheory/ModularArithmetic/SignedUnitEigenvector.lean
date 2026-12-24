import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection

/-! # Moments against a multiplicative signed array

Only the first argument of the multiplication law must be a unit.
At a unit shift s, the moment scales by the value at the inverse
residue. This avoids dividing by the value at s. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open ModularArithmetic (inverseResidue subst_inverseResidue undo_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicativeAt (y : ZB) (N z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (y.val (rem (Syn.shift i * var 0) (Syn.shift N)) (Syn.shift z))
      (y.val (Syn.shift i) (Syn.shift z) * y.val (var 0) (Syn.shift z)))
ipra_subst multiplicativeAt [Syn.subst_shift,Syn.shift_subst,ZT.subst_eq,ZT.subst_mul,
  ZB.subst_val,rem,subst_ap2]

def multiplicative (y : ZB) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (gcd (var 0) (Syn.shift N) ≐ one) ⟶
    multiplicativeAt y (Syn.shift N) (Syn.shift z) (var 0))
ipra_subst multiplicative [Syn.subst_shift,Syn.shift_subst,↓Gcd.subst_gcd,subst_multiplicativeAt]

theorem multiplicative_at (y : ZB) (z : PTm n) {N i j : PTm n}
    (mult : Γ ⊢[PRAAx] multiplicative y N z) (hi : Γ ⊢[PRAAx] lt i N)
    (ui : Γ ⊢[PRAAx] gcd i N ≐ one) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (y.val (rem (i*j) N) z) (y.val i z * y.val j z) := by
  have row : Γ ⊢[PRAAx] multiplicativeAt y N z i := by
    ipra_elim mult at i with [hi,ui] using [multiplicative,↓Gcd.subst_gcd,subst_multiplicativeAt]
  ipra_elim row at j with [hj] using [multiplicativeAt,ZT.subst_eq,ZT.subst_mul,
    ZB.subst_val,rem,subst_ap2]

theorem inverse_value (y : ZB) (z : PTm n) {N s j : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (mult : Γ ⊢[PRAAx] multiplicative y N z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (y.val j z) (y.val (inverseResidue s N) z * y.val (rem (s*j) N) z) := by
  have inv := UnitReflection.inverse_row hn us
  have eq : Γ ⊢[PRAAx] rem (s * inverseResidue s N) N ≐ rem one N :=
    (rem_of_eq (mul_comm _ _)).eqTrans (inv.andE₂.andE₂.eqTrans (Euler.rem_small hn hn).eqSymm)
  have back := undo_unit _ _ _ _ (le_trans Common.one_le_two hn) eq hj
  have h := multiplicative_at y z mult inv.andE₁ inv.andE₂.andE₁ (Euler.rem_lt hn (s*j))
  exact ZT.derive ((ZB.toZ_val_congr y back.eqSymm (.eqRefl z)).trans (ZT.toZ_eq h))

private theorem eigen_term (g y : ZB) (x z : PTm n) {N s j : PTm n}
    (h : Γ ⊢[PRAAx] ZT.eq (y.val j z)
      (y.val (inverseResidue s N) z * y.val (rem (s*j) N) z)) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.dotBody g y).val j (pairT x z))
      (y.val (inverseResidue s N) z * (ZB.dotBody g (pull y)).val j (pairT x (params N s z))) := by
  ipra_zlc ZB.dot_at (Γ := Γ) g y x z j -
    ZT.toZ Γ (y.val (inverseResidue s N) z) * ZB.dot_at (Γ := Γ) g (pull y) x (params N s z) j +
    ZT.toZ Γ (g.val j x) * (h - ZT.toZ Γ (y.val (inverseResidue s N) z) * pull_at (Γ := Γ) y N s z j)

theorem moment_eigen (f y : ZB) (x z : PTm n) {N s : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (mult : Γ ⊢[PRAAx] multiplicative y N z) :
    Γ ⊢[PRAAx] ZT.eq (moment f y N x z s) (y.val (inverseResidue s N) z * ZB.dot f y N x z) := by
  apply ZT.derive
  rw [ZT.toZ_mul,← ZT.toZ_eq (pull_dot f y x z (le_trans Common.one_le_two hn) us)]
  unfold moment ZB.dot
  refine ZB.toZ_sum_scale _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hn,us,mult] using [subst_pairT,subst_params,ZB.subst_val,
    subst_inverseResidue,↓Gcd.subst_gcd,subst_multiplicative]
  exact eigen_term (pull f) y _ _ (inverse_value y _ hn us mult hj)

#print axioms subst_multiplicativeAt
#print axioms subst_multiplicative
#print axioms multiplicative_at
#print axioms inverse_value
#print axioms moment_eigen

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
