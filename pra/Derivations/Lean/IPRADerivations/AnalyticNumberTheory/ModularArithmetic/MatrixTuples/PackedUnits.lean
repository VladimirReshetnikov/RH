import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProduct
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Core.BoundedSums

/-! # Right multiplication by a unit or a zero matrix -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word rem_zero_left)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i j A : PTm n}

def unit (p k : PTm n) := pack (eqb (var 0) (var 1)) p k k zero

ipra_subst unit [subst_pack]

theorem entry_lt (m A i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (entry p m A i j) p :=
  (div_mod_at (Common.pos_of_one_le hp)).andE₂

theorem unit_lt (k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (unit p k) (size p k k) := pack_lt _ _ _ _ hp

theorem unit_at (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p k (unit p k) i j ≐ eqb j i := by
  refine (pack_at _ _ (le_trans Common.one_le_two hp) hi hj).eqTrans ?_
  have e : Γ ⊢[PRAAx] inst3 (eqb (var 0) (var 1)) j i zero ≐ eqb j i := by ipra_eval []
  exact (congrAp2 remF e (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_two_le hp) (lt_of_le_of_lt (Common.eqb_le_one _ _) hp))

theorem dot_unit (m A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] dot p m k A (unit p k) i j ≐ entry p m A i j := by
  unfold dot
  refine (sum_supported_at _ hj ?_).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans ?_)
  · ipra_enter [ha,ne] with [hp,hj] using [subst_args,subst_unit]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans
      (mul_eq_zero_of_right ((unit_at hp ha hj).eqTrans (eqb_of_ne ne)))
  exact (congrMul (.eqRefl _) ((unit_at hp hj hj).eqTrans (eqb_of_eq (.eqRefl _)))).eqTrans
    (Common.mul_one_right _)

theorem mul_unit (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] mul p m k k A (unit p k) ≐ A := by
  have h := le_trans Common.one_le_two hp
  refine ext h (mul_lt _ _ _ _ _ h) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [subst_entry,subst_mul,subst_unit]
  exact (mul_at _ _ _ h hi hj).eqTrans ((congrAp2 remF (dot_unit _ _ _ hp hj) (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_two_le hp) (entry_lt _ _ _ _ h)))

theorem zero_lt (m k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt zero (size p m k) := pw_one_le (pw_one_le hp m) k

theorem dot_zero (m l A i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] dot p m l A zero i j ≐ zero := by
  unfold dot
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ha] with [hp] using [subst_args]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right (coef_zero_word hp _))

theorem mul_zero (m l k A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k A zero ≐ zero := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_mul]
  exact (mul_at _ _ _ hp hi hj).eqTrans ((congrAp2 remF (dot_zero _ _ _ _ _ hp) (.eqRefl _)).eqTrans
    ((rem_zero_left hp).eqTrans (coef_zero_word hp _).eqSymm))

#print axioms mul_unit
#print axioms mul_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
